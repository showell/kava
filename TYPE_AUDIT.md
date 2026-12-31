# Type audit, pass 1 (q495)

The working file of the type audit Steve asked for on 12-29: every type in
the compiler that can represent something its code guards against, ignores
or classifies at runtime, and every wrong shape that leaves no guard, each
traced to its root and grouped by root, upstream first. Each entry was read
in the code before it was written here. It is deleted when the fixes land
(q496). Steve reviews the ranked note made from it before any fix.

Each root says: where it lives; what it allows or conflates; what it
should be; every symptom it causes; what the fix deletes; what it depends
on; whether it can change a byte.

Tools used: `survey_symptoms` (the census, `group=1`), `map_table_flow`,
`map_constructor_flow`, and reading.

Line numbers are the compiler's at 97c1116 (12-30), after q515's two
commits and the x86 refactor; git holds every earlier form.

## Layer 1: lex, parse, check, vocabulary

The census finds little here: no guard or guard arm, one boundary
(Vocabulary.Unsigned.make), four bool matches, ten partials, 24 bare fields
and 24 `id_index` (an abstract id turned back into an int). The roots are
in the shapes. A cold review (12-30) found roots 2, 3, 6 and 7 and
regrouped 1 and 4; each of its claims was read in the code before it
went in.

### 1. Ids: identity, allocation and number, all one int

- **Where:** check.ml:3-113, the six id modules Frame_slot, Local,
  Array_local, Func, Global and Array_global. Each is made from any int
  (`make : int -> ...`, sealed inside check.ml) and gives its int back
  (`index`, exported by check.mli). The ints come from four counters in
  `checking` (check.ml:1836-1845: `local`, `global`, `array` and `func`),
  each bumped by hand (`func + 1`, `global + 1`), and from `local`, the
  next free frame slot, threaded through step, steps, loop and looped_body
  (check.ml:1535-1668: `Local.make local`, `local + 1`, `local + 2`).
- **It is three things in one int:**
  - **identity:** compare, key and map by the id;
  - **allocation:** the hand-threaded counters, and frame layout by
    counting (`binds`, `most_indexed`, callers_frame);
  - **a function's number:** an output of the final function list, not
    its identity.
- **Allows:** two ids minted from one int; a slot skipped; an id compared,
  keyed or indexed as the int it hides; a function's identity changing
  when the list is renumbered.
- **Symptoms in this layer:**
  - Locals compared by slot: `local_index l = local_index local`
    (check.ml:1097-1098), and `local_slot l = local_slot counter`
    (by_counter, 1193-1196).
  - Int-built Hashtbl keys: fixed_length.global, reach.Passes' callee and
    slot, frame.Function_frame and array_key (1439-1533).
  - A function found by its position: `call_lists.from_each_function : int
    list list` read with `List.nth` (the census's `reached` and
    `calls_itself` partials, 2030-2039), and `inlining.callees` an `(int *
    callee) list` (2202, 2248).
  - A dense renumbering after inlining, there only to keep position and
    identity one (Walk_program_to_keep_only_the_functions_it_is_given_and_number_them_densely,
    2459-2575, its `List.assoc` a partial).
  - read_as_literal finds a global by `Global.index` (2582-2583).
  - The inliner renames slots by arithmetic on ints: callers_frame's `slot
    : int -> int` (2097-2110), and `Local.make (renaming.slot ...)` (2115).
  - **An inlined call's result slot is computed twice.** callee_body binds
    the value at `Local.make (parameter_count + binds statements)` (2206),
    and the caller reads it back at `Local.make (frame.slot (List.length
    arguments + binds statements))` (2378), each from its own arithmetic.
    If either changes alone, inlining reads a wrong slot and nothing
    refuses it.
  - **The inliner finds an array parameter's argument by position:**
    `List.nth renaming.arguments (array_local_slot parameter)`
    (2117-2126). That works only because parameter_of numbers both kinds
    of parameter by position (63-67, 80). Its three fallbacks are
    unreachable, and each hands back the parameter unrenamed rather than
    failing:
    - a Scalar_argument at an array parameter's place, which passed
      refuses (967-972);
    - a scalar that differs (root 2);
    - Choose_held, which arrays_held blocks first (2249, 2317).
  - Downstream, to trace in each layer: `X.index` 97 times (check 16,
    lower 12, vm 8, wasm 33, x86 20, pascal 8), and per the review, a
    Proof finding its Range by the counter's slot (lower.ml:394, to read
    there).
- **Should be:**
  - each id with an `equal` (a `same` witness for the typed ones) and a
    `compare`, and a typed map keyed by it;
  - minted only by the thing that allocates it: a Frame that hands out
    the next Local and says its size, and a program that hands out Funcs;
  - a function's number derived from the final list at emission.
  - The review's sketch: `Func.id` carrying what the function gives;
    `Frame.fresh : t -> 'k scalar -> binding -> 'k Local.t * t`;
    `Call` holding a `'k scalar Func.id` rather than a copy of the whole
    Func.t; callee_body returning the Local it mints; and the inliner's
    renaming a Local map.
- **The fix deletes:**
  - the int comparisons and the int-built keys;
  - `List.nth` and `List.assoc` over function numbers, and likely the
    renumbering pass;
  - the twice-computed result slot;
  - the positional argument lookup and its three fallbacks.
  - Later layers keep `index` only where they emit a number.
- **Depends on:** nothing upstream; every later layer depends on it.
- **Bytes:** none, if every number stays as it is.

### 2. The scalar index is coarser than the scalar

- **Where:** vocabulary.ml:93-95. `Integer_scalar : integer -> integer_valued
  scalar` gives u8, u32, i32, u64 and i64 one index. So `Same` proves only
  "both are integers", and `Binary : 'k operator * 'k arithmetic * 'k
  arithmetic` (check.ml:191) lets a u8 meet an i64 with no OCaml type
  error. Only check's runtime `same_scalar` (`if f = w`, vocabulary.ml:102)
  stops it.
- **Symptoms:**
  - same_held's scalar test (check.ml:131-135), whose None is dead once
    the identities match, since one array holds one scalar;
  - the inliner's "scalar that differs" fallback (2125);
  - read_as_literal's fallback (2583);
  - lower's `mismatched` invalid_args (the q498 seed: lower.ml:350, 352,
    361, 370 and 547; to read there).
- **Should be:** indexed by the scalar itself (`U8 : u8 scalar | ... | F64 :
  f64 scalar`), with an `'k integer` witness where any integer is meant.
  It pairs with root 1's typed keys; without them, lower loses `'k`
  through its int-keyed maps anyway.
- **Depends on:** root 1, for it to reach lower.
- **Bytes:** none. It costs annotations everywhere.

### 3. Facts derived from a node, stored in it, and kept true by hand

- **Where:** Range's `lengths` and `guard` (check.ml:217-225) are analyses
  of its `body` (range_with_lengths_and_guard, 1421-1429), stored beside
  it.
- **Symptoms:**
  - Each rewrite of a body must recompute them, and two do (2190, 2398).
  - Others copy them unchanged: the proving walk rewrites an inner loop's
    body and keeps its guard (1355-1366), and read_as_literal rewrites
    `lo` and `hi` and keeps both (2645), though proof_of depends on what
    `lo` is (1411-1419).
  - Walk_fixed_loop_body_to_mark_each_range_loop_inside_as_fixed_outside
    overwrites `lengths` after the fact (1393-1406).
  - Guard keeps a copy of the counter taken from its Proof (161-163),
    which always equals the Range's counter.
  - range_loop.step is a `counter_step option`, None exactly when the
    body's last statement returns (229, 1382-1391).
  - A function body's "returns only at its end" form is found after the
    fact by a retyping walk (1702-1730, 1870-1901).
- **Today:** every stale copy is safe. Read through, each costs at most an
  extra bounds check: a stale guard names an array the body may no longer
  index, and literal reading can only turn Unproved into Proved, which
  the stored value then misses. But the guard decides which bounds checks
  are dropped, so a stale one that claimed too much would be a silent
  memory-safety bug in wasm and x86.
- **Should be:** computed where it is used (lower), or held by a type that
  is built only from its body, so a rewrite can't keep an old one. Guard
  holds only its held.
- **Depends on:** nothing.
- **Bytes:** none, if each loop's guard and lengths come out as they do now.

### 4. Two walks type an expression (a bug: q515)

- **Where:** check.ml:529-586. operand_type, arithmetic_type and expr_type,
  and the operand_literal family beside them, redo the scope lookup that
  `operand` does (715-793). paired (847-862), declared_arithmetic (878),
  builtin_call (906-959), printed (1023-1033), Expect (1576-1587) and Range
  (1641) each dispatch on what the first walk says, then run the second.
- **Allows:** the two walks to disagree. The first gives `some_scalar
  option`, None for two things: a literal with no type of its own, and a
  name or call that is no scalar value (a void call, an array, a
  function, an unbound name).
- **Symptom:** array_argument's `scalar ()` read None as i64, so a void
  call passed for an array parameter was refused as "an integer is here
  where an array is wanted". q515 fixed it (test
  void_call_for_array_parameter): the walk now says Typed, Literal or
  Not_scalar, and a Not_scalar argument is checked as a scalar first. The
  two walks remain, and this root with them. Every
  other consumer runs the second walk after a None and refuses rightly.
  The review traced void calls, arrays and literals through each. It
  also found `to_f64(array)` refused with "where an i64 is wanted",
  truthful but misleading.
- **Should be:** one synthesising walk that gives a typed expression, a
  literal still to be typed by where it stands, or "no scalar value"
  carrying what the expression is, for the refusal.
- **The fix deletes:** the first walk, the operand_literal walk, and each
  caller's dispatch.
- **Depends on:** nothing.
- **Bytes:** refused programs' messages only (q515's test, perhaps
  to_f64's); no code.

### 5. A function's body: two axes flattened into four constructors

- **Where:** check.ml:231-239. `func` is Valued or Void, and each has a body
  that returns anywhere or only at its end: four constructors.
- **Symptoms:** each consumer writes four arms to reach "its statements":
  - function_index, function_parameters, function_locals and
    function_most_indexed (466-484);
  - function_body_lengths (1431-1437);
  - checked_items (1870-1901);
  - the reach walk (1497-1501), the call-list walk (2020-2025) and the
    numbering walk (2559-2571);
  - with_callee_if_inlinable (2346-2360), the inliner's func
    (2427-2438) and the literal walk (2659-2665);
  - downstream, vm.ml:212-219 and each backend's function match.
  - Each walk also takes a `values` closure to reach a Return's
    expressions (1173, 1485, 2002), and the returning record carries
    another (512-516).
- **Should be (the review's sketch):** a witness of what a function gives:
  `('g, 'r) returns = Value_returns : ('k scalar, 'k expr) returns |
  Void_returns : (unit, unit) returns`, a `'g tail` (`Gives` of an expr or
  `Falls_off`), and a body that is `Returns_anywhere` of a witness and
  statements or `Returns_at_end` of statements and a tail.
- **The fix deletes:** two of each four arms, and the `values` closures.
- **Depends on:** nothing.
- **Bytes:** none. It is mechanical.

### 6. Parse's types admit what check refuses

- **Where:**
  - Parse.statement (parse.ml:94-98) is one type for the top level,
    function bodies and the library. So a Function can stand nested
    (refused at check.ml:1680), and a Let or Step can stand in the
    library (refused at 1935).
  - Const_each of binding (parse.ml:89) admits an array binding, which
    check refuses (1124); parse already refuses an array let itself
    (parse.ml:607).
  - Grouped (parse.ml:65) keeps parentheses, so check calls `bare` ten
    times (628-1007).
- **Should be:** an item type and a statement type; Const_each of a scalar
  binding; and Grouped only where it means something (a parenthesised
  ternary), Negated holding an arithmetic.
- **The fix deletes:** check's Nested_function, Library_statement and
  in-loop Array_binding refusals, which move into parse, and the
  `bare` calls.
- **Depends on:** nothing.
- **Bytes:** a refusal can move (its text, or its column for Grouped);
  no code.

### 7. The language's words are defined once per layer (a question for Steve)

- **Where:**
  - `<` is three types: Lex.Less (punctuation, lex.ml:10), Parse.Less
    (parse.ml:54) and Vocabulary.Less (vocabulary.ml:200), joined by
    converters (relation_of, vocabulary.ml:265-271).
  - The type names are three enumerations, Lex.type_word, Parse.annotation
    and Vocabulary.integer, joined by four converters.
  - Position is two records: Lex.position, which Parse aliases, and
    Vocabulary.position (205), copied by position_of (273).
  - F64 has three wrappers and Magnitude two. These follow the rule
    that a new representation hides the old, and are not findings by
    themselves.
- **The root:** the layer order. vocabulary.ml sits above parse and reads
  Parse's types; lex and parse can't use vocabulary's.
- **Question for Steve:** may vocabulary move below lex, so each word has
  one type?
- **Bytes:** none.

### 8. Each analysis walks the whole checked tree itself

- **Where:** a dozen walk modules (check.ml:387-417, 1080-1093, 1131-1191,
  1198-1258, 1272-1377, 1393-1406, 1443-1506, 1702-1730, 1961-2028,
  2041-2093, 2112-2198, 2459-2575, 2577-2677), each 40-120 lines,
  repeating the traversal over operand, argument, array_expr, arithmetic,
  expr, comparison, step, looped and statement.
- **What it is:** duplication, not a type gap. A fold or map over the tree
  would leave each walk its few interesting arms. OCaml's GADTs make a
  generic fold awkward, since each arm is typed.
- **When:** after roots 1-5, which change the walks.

### 9. Smaller shapes in this layer

- **Local carries its binding as a field beside Let_local** (check.ml:15-45),
  a runtime view: Let_local.of_local is an option, and Let_local.renamed
  re-mints a Local with Let written in.
- **Inlined.t is checked** (2679-2689): it hides nothing of what inlining
  sets up (dense numbering, no inlinable call left).
- **The inliner's proof renaming is dead.** proof (2128), Index_proved's
  arm (2137) and Assign_proved's (2179) rename proofs in a callee's body,
  but a callee holding a loop is never inlined (2355), and a proof stands
  only inside a range.
- **Func.parameters drops the names** its locals were made from, so
  checked_items zips them back with `List.combine parameters locals` (1853;
  a census partial).
- **Vocabulary.value_of** (vocabulary.ml:63-69) checks U8, U32 and U64
  against their range by Unsigned.make's `invalid_arg` (the census's
  boundary), but truncates I32 silently with `Int64.to_int32`. Every
  caller passes bits in range (check.ml:594, 615, 1383; vocabulary.ml:71,
  75), so neither fires today. A checked magnitude in the type would make
  that so by construction.

### Layer 1's ranking

1. Root 1, the ids. It has the most symptoms, in every layer; it changes
   no byte; and roots 2 and 3's fixes lean on it.
2. Root 3, the derived facts: the only root here that could one day drop
   a bounds check silently.
3. Root 4, the two typing walks. It holds the q515 bug and duplicates the
   checker.
4. Root 2, the scalar index. High value, but it costs annotations
   everywhere, so it goes after root 1.
5. Root 5, the body shape: mechanical, with many arms.
6. Root 6, parse's width: cheap, and it moves refusals to where they
   belong.
7. Root 7, the words per layer, which waits on Steve's answer.
8. Root 8, the walks, which waits for the roots above.

## Layer 2: lower

The census: one guard (`mismatched`), ten guard arms, five bare fields, one
`int_key` (`Slots = Map.Make (Int)`), and seven `id_index`. Each guard arm
traces upstream to layer 1's roots 1 and 2, or to roots 11 and 12 below.
A cold review (12-30) found roots 15 and 16 and the fix for 12, and
corrected 10 and 13. Each of its claims was read in the code before it
went in.

### 15. Which bounds checks a branch may reuse is kept by convention, not by type

- **Where:** lower.ml:278 and 309. `established` (the bounds checks and
  values already computed) is one mutable record shared by every `{ env
  with ... }` copy of env. Only `nested` (309), which copies it, stops a
  fact found in a branch from being reused after the branch: If (612,
  613), While (621, 625), Range's body (642) and giving (406) each call
  nested. Each `defs` ref is tied to its env only by its caller, and
  flushing defs is written four ways (339, 407, 624, 710 and 714).
  `numbering`, in the same env, follows the opposite rule: one counter,
  shared by all.
- **Allows:** a missing `nested` reusing a bounds check made in one branch
  in code the branch doesn't dominate. That is wrong code, with no trap
  and no guard: an unchecked index.
- **Today:** every site calls nested where it must (each one read), and
  each has a mutation that a program kills (quality_assurance/mutations.shale:
  lower_checks_leak_out_of_branches, lower_branch_keeps_checks,
  lower_otherwise_keeps_checks, lower_while_keeps_checks,
  lower_range_body_keeps_checks, lower_choice_keeps_checks). The 12-30
  tests value_computed_only_in_an_untaken_else and
  value_computed_only_in_a_while_that_never_runs kill the two that had
  no oracle (the else branch's mutant died only by a frozen benchmark's
  bytes). While nests twice (621, 625), and either nesting alone holds:
  the condition runs last before the loop exits, so its checks stand
  after it. A shape that needed one would leave no room for the extra.
- **Should be:** a scope that only nested can make, holding env and defs
  together, so code that enters a branch has no way to keep the outer
  facts writable. Or established threaded functionally, as block threads
  env.
- **Why it ranks first in this layer:** every other root's failure is
  loud (an invalid_arg); this one's is silent.
- **Depends on:** nothing.
- **Bytes:** none.

### 10. Check's locals and arrays arrive as ints, and lower rebuilds their types

- **Where:**
  - lower.ml:198-288: `Slots = Map.Make (Int)`, keyed by
    Check.Frame_slot.index;
  - `env.locals : local Slots.t`, where `local = Bound_value : 'k Value.t ->
    local | Bound_var : 'k Var.t -> local` (252), an existential that hides
    `'k`;
  - `env.arrays : array_local Slots.t` (253), the same for headers.
- **Symptoms:** nine of the census's ten guard arms (the tenth is root
  12's):
  - read (347-353): two `mismatched` arms, and "a local read before it is
    bound";
  - header (355-362): `mismatched`, and "an array read before it is bound";
  - hoisted_elements (365-372): `mismatched`;
  - assignment (544-549): `mismatched`, "an assignment to a const" (root
    11) and "an assignment before its let".
  - Each recovers `'k` with `same_scalar`, which layer 1's root 2 makes
    coarse, and each finds its entry by an int, which layer 1's root 1
    makes possible to miss.
- **Should be:** maps keyed by check's own typed ids (layer 1's root 1).
  In OCaml, a map keyed by typed ids still needs a type-equality witness
  at lookup, so the per-site `same_scalar` arms shrink to one witness test
  inside the map. Locals are bound before they are read in check.run's
  tree. But Lower reads Check.inlined, and the inliner makes locals by
  slot arithmetic (check.ml:2115, 2378, 2420, 2430; layer 1's root 1). So
  the "before it is bound" arms guard the inliner too, and they go only
  when it maps typed locals.
- **The fix deletes:** the `mismatched` arms and helper. The "before it
  is bound" arms go once the inliner is typed as well.
- **Depends on:** layer 1's roots 1 and 2.
- **Bytes:** none.

### 11. Assign widens a let into any local, so lower must refuse a const it can't meet

- **Where:** lower.ml:586. `assignment env (Check.Let_local.local local)`
  throws away what Let_local proves, and assignment then looks the slot up
  among all locals (544-549). bind (535-542) decides Value or Var from
  Local.binding, a runtime field (layer 1's root 9).
- **Allows:** a const reached by an Assign, refused only at run time
  ("Lower: an assignment to a const", 548).
- **Should be:** lets kept apart from consts. A map from Let_local to Var
  that only bind's Let case fills, and Assign looks up by its Let_local.
  Or check's Local split into Const and Let ids, so binding is a type and
  not a field.
- **The fix deletes:** 548, and Local.binding's runtime test in bind.
- **Depends on:** layer 1's root 1 (typed keys); with it, layer 1's root
  9's binding field.
- **Bytes:** none.

### 12. Bounded is an integer under another name

- **Where:** lower.ml:88-98 and 154-157. A Bounded is minted with its own
  index, and both backends then make it an alias of the integer it
  bounds: wasm.ml:619, 622 and 675, x86.ml:695, 696 and 793. For a proved
  index, the integer is the range's counter. So lower keeps a whole
  apparatus to say which Bounded belongs to which counter:
  - `proving` and its `counter_slot` (256, a census bare field);
  - `pairs` of Proved_pair;
  - `env.ranges`;
  - Range's `proved : Bounded.t list` (178), which the backends alias to
    the counter;
  - proved_at's search by counter slot and its guard, "Lower: a proof
    outside its range" (391-402);
  - `passed`'s `Arrays.choose_opt` (424), which picks an arbitrary bounds
    check of an operand and is harmless only because every Bounded of
    one operand aliases one register.
- **Today:** a proof can't escape its range. Proofs are made only in a
  range's scope (check.ml:1651), by the guard's walk (check.ml:1264-1285)
  and by the inliner, and the inliner's proof renaming is dead, since a
  callee holding a loop is never inlined (check.ml:2355).
- **Should be:** a Bounded holding its integer (`Bounded.value : t ->
  integer_valued Value.t`). A proved index is then the counter's Value,
  which env.locals already holds (630, 642), and the backends read the
  value rather than alias an id.
- **The fix deletes:** all of the above, and the backends' six alias
  calls, proved_at's search by counter slot (a root 1 symptom) with them.
  It touches the code roots 3 and 15 touch, so the three are one design:
  a proof is a value, scoped by the code that dominates it.
- **Bytes:** probably none, since the aliases are renamings; same_bytes
  decides.

### 16. Smaller shapes in lower

- **The backends ask constant_given what lower already knows.**
  constant_given (240-250) is a structural test that wasm (595) and x86
  (670) each run on a Choose's branches. But lower knows each temporary's
  constant (`numbering.known`), and the test misses a branch that reads a
  const bound to a constant (`computed = []`). `giving` could carry the
  constant. Bytes: more selects, a behaviour change held by outputs.
- **passed builds an operand key by hand,** `Temporary (Value.index left)`
  (424), not with operand_key (311). It is right only because 421 has
  already dropped known lefts.
- **The guard at 423** (`integer <> Small.integer by`) classifies which
  integer `integer_valued` hides: layer 1's root 2 again.
- **reused's F64 arm** (329) is forced by Computed's key (`integer_valued
  operator`, 273), not by a fact about f64. This one is taste.
- **The hoisting is not recorded on the program it built.** `program`
  takes `~hoisting` (721), but a program lowered for wasm can be handed to
  x86 (kava.ml:25 builds both). A phantom type, or one entry point per
  backend, would hold it.
- **Ints kept beside the ids that wrap them:** `fixed : int Slots.t` (287),
  `program.globals : int` and `arrays : (some_scalar * int) list` (195) are
  keyed by, or count, the same ints Global and Array_global wrap (root 14).

### 13. What a range loop does is written three times (by design, two IRs)

- **Where:** the VM runs Check's tree, neither inlined nor lowered (`Vm.run
  checked`, kava.ml:20), and Pascal, its own binary, reads Check's tree
  too. Wasm and x86 read Lower's program. That is Steve's design, not a
  finding: "We generally want our VM to be the backend that does the most
  straightforward 'interpretation' of what the user wrote. Likewise for
  Pascal." (12-28, WORKING.md).
- **Symptoms:**
  - The meaning of a range loop (start at lo, test `<`, add 1) is
    written in Check.range_loop (check.ml:1382-1391), wasm (wasm.ml:672-683)
    and x86 (x86.ml:789-799). Lower doesn't write it at all; it hands
    Range to each backend.
  - Check.range_loop and its `step : counter_step option` (layer 1's root
    3) exist only for the VM (vm.ml:176) and Pascal (pascal.ml:222).
  - The VM takes the guard (Check.guarded_loop, vm.ml:189) and checks
    the fixed lengths (Fail_unless_same_length, vm.ml:175); Pascal takes
    neither (to read in Pascal's layer).
- **Should be:** what a range loop does in one place both IRs share, say
  a Range in Lower that carries its step, as Check.range_loop does,
  rather than each backend writing it.
- **Bytes:** none.

### 14. Lower's own ids repeat check's shape six times

- **Where:** lower.ml:3-112. Value, Header, Elements, Var, Global and
  Array_global are one module written six times (`{ index : int; scalar :
  'k scalar }`, make, index, scalar), plus Bounded and Func. Each is made
  from a counter in `numbering` (200-210: `mutable temporaries`, `mutable
  variables`) or from a check int (global_of, array_global_of, func_of,
  342-344).
- **What it is:** layer 1's root 1 again, in lower, and duplication. One
  functor would make the six. These ids rightly hide check's (the rule
  that a new representation hides the old), so they stay apart, minted
  by one allocator.
- **Bytes:** none.

### Layer 2's ranking

1. Root 15, the scoping of established facts: the only shape here whose
   failure would be silent.
2. Root 12, Bounded holding its integer: it deletes the most and needs
   nothing from layer 1.
3. Roots 10 and 11 fall out of layer 1's roots 1 and 2.
4. Root 13's single home for a range loop.
5. Root 16's small items, then root 14's functor.

## Layer 3: vm

The census: two guards, 25 guard arms, 15 bare fields and one `id_index`.
Nearly all of them are one root. A cold review (12-30) confirmed it, use
by use, and found root 19; each claim was read in the code before it
went in.

### 19. A broken claim escaped the VM's outcome as an OCaml exception (fixed 12-30, q516)

Fixed: Fail_unless_same_length raises Claim_broken, execute gives Broken
with the printed pieces, and Driver gives it broken_status (3); the unit
test broken_claim_test runs code that prints and then breaks the claim
through read's verifier. stuck and entry still call failwith; they are
dead after read, and root 17 deletes them. The entry as found:

- **Where:** vm.ml:955-958. execute's handler turns Trap into Trapped and
  Expect_failure into Failed, and nothing else. `stuck` (820), entry
  (826) and Fail_unless_same_length (880) each call failwith, so their
  Failure escapes through kava_vm (kava_vm.ml:11) and the playground
  (playground.ml:8). The pieces printed so far are lost: kava_vm prints
  them only after execute returns.
- **Reachable:** stuck and entry are unreachable after read (root 17).
  Fail_unless_same_length fires only if check's fixed-lengths claim is
  wrong, that is, on a compiler bug: the one time its message matters,
  it comes out as "Fatal error: exception Failure" with the program's
  output gone.
- **Should be:** an outcome of its own for a broken claim, the printed
  pieces flushed first, with its own exit status in Driver.
- **Bytes:** none for any program; a VM run that breaks the claim changes.

### 17. The VM's code is verified, but the proof isn't a type

- **Where:** vm.ml:482-543 and 545-692. read, the decoder of kava_vm's
  bytes, already verifies the code: depth_after checks each op's stack
  depth, each slot, global and array index, each call's arity and result,
  each body's slots against its arguments (654), and that each function
  ends as its kind must (Return in a valued one, Leave or falling off in
  a void one, falling off in main, which takes no arguments and leaves
  nothing, 665). But read returns `code`, the same type lower makes
  (vm.ml:34), and execute (805-958) takes any `code`. Every caller of
  execute goes through read: kava_vm.ml:11 (by decoded) and
  playground.ml:8. kava.ml only encodes.
- **Symptoms:** execute re-handles what read proved:
  - `stuck ()`, "an op found too few values on the stack", at the 21 places
    an op pops (the census's 19 guard arms over `stack`, the one over `run
    depth frame stack test` and the one over `'a list`);
  - Call's three `leaves` arms (926-928, the census's three over
    `leaves`), which call stuck too. A valued function's body must end
    in Ends, which only Return, Leave or a Choose whose arms both end can
    give, so every path raises.
  - The review checked each of the 24 uses against depth_after's rules
    (While, Choose, Call, New_array, slots) and found every one dead.
- **Not proved:** that a value used as an array reference is one.
  References and numbers share `int64` on one stack. A global array's
  reference is `Constant (Int64.of_int index)` (vm.ml:83), the same bytes
  as a number, and a body's header gives only its argument count, not
  which parameters are arrays. So entry (821-827) checks at run time: "a
  reference to no array". It also guards a second fact, that the array
  has been made (`heap.(i)` is None until its New_array runs).
- **Should be (the review's choice, and mine):** read decodes the
  verified stack code into a tree, each op holding its operands ("parse,
  don't validate"). It fits the VM's role, plainly interpreting what was
  written (Steve, 12-28). The verifier already simulates a stack; it
  would push partial trees instead of depths. A sketch: numbers and array
  references as two types (`array_ref = Global_array of int | Param_array
  of int | Chosen_array of test * array_ref * array_ref`), a `test` record
  naming a comparison, and statements indexed by valued or void, so
  Return stands only in a valued body. A kind-tracking verifier instead
  would leave execute matching on a list, with impossible arms still.
  - Proving references in the bytes needs a format change: an op for a
    global array's reference, and the parameters' kinds in each body's
    header. Bytes change.
  - Evaluation order: the tree's evaluator must bind operands left to
    right with `let`, since OCaml evaluates a tuple's parts in no fixed
    order and a call can print.
- **The fix deletes:** stuck and its 24 uses, and, with the format change,
  entry's reference check. That an array is made before it is read is a
  fact about check's order of globals; to read there.
- **What stays, rightly:** Fail_unless_same_length is the VM checking
  check's fixed-lengths claim at run time, a check by design (root 19
  fixes how it reports). The traps (bounds, overflow, depth) are the
  language's.
- **Depends on:** nothing.
- **Bytes:** none for the tree; .kvm bytes for the reference proof.

### 18. Smaller shapes in the VM

- **The format is written three times:** op (2-30), opcode (232-290),
  opcode_byte (292-320) and opcode_after (322-350), with encode_ops
  (374-409) and read (545-692) the two halves of one format. Adding an op
  means each in step. opcode_after's chain is checked by nothing the
  compiler sees: an op missing from it can't be decoded. The gate's
  "every VM opcode in some program's VM code" holds that each is used,
  not that each decodes. The same `listed` successor chains enumerate
  vocabulary's types (vocabulary.ml:3-7, 21, 203, 213, 219-227, 242-251).
  A tree decoder (root 17) doesn't remove this.
- **A comparison has no type:** comparison returns a bare tuple (number,
  relation, ops) (122), its scalar from the left operand alone, and
  Choose, While and Expect each split it into ops that push both sides
  and an op that pops them. Root 17's tree names it.
- **The frame's layout is counted:** slots = function_locals +
  function_most_indexed (vm.ml:207, 225), and a range loop's recorded
  lengths sit at `base + k` (172), which can't collide, since check marks
  every range loop inside a fixed loop as fixed outside (check.ml:1425).
  Layer 1's root 1 (allocation by counting).
- **The leaves flag is a u32 of 0 or 1,** its conversion written twice
  (419, 672); `role` (480) restates leaves plus "is main". read's
  `indexed` bounds its u32 by the file's end, not the block's, so an
  overrun is refused one byte late (correct, but the reported byte is
  off).
- **Each arithmetic op carries some_scalar,** and depth_after spells out
  every integer for exhaustiveness (500-513). That is taste; it holds
  the match exhaustive when a scalar is added.
- **Dropped 12-30 (q518, seed 1247; Steve: "drop"):** the VM lowers a
  guarded range loop as an unguarded one, once, as written; 8 programs'
  VM code changed, no output. The question it answered:
- **A question for Steve:** the VM lowers check's guard, copying a guarded
  loop's body into a fast arm and a checked one (189-191). In the VM it
  buys nothing, since Growable bounds-checks every index either way, and
  it doesn't check the guard's proof either. Should the VM drop it, as
  "the program as written" suggests? The fixed-lengths recording (174-175)
  earns its place: it checks check's claim.

### Layer 3's ranking

1. Root 19, the escaping Failure: reachable on a compiler bug, losing the
   output that would show it.
2. Root 17, the tree decoder: deletes 24 dead arms and names the
   comparison.
3. The guard copy question for Steve.
4. Root 18's format table, then the smaller shapes.

## Layer 4: wasm

The census: five guard arms, seven partials (six in encode), 34 bare
fields and three `int_key` tables (frame.reads, pointers and variables).
A cold review (12-30) found roots 23 and 24, checked every overflow
sequence in binary (144-184), the memory layout and the f64 scratch
sizes, and found no wasm emitted wrongly. Each claim was read in the
code before it went in.

### 23. A valued function's end is valid wasm only because every function checks its depth

- **Where:** wasm.ml:1025-1043, with 691-694 and 700. with_trap_blocks adds
  `Unreachable` after a body's trap blocks only when the body uses a trap
  (1043). A valued function whose last statement is an If that returns in
  both branches leaves an empty stack at its `end`, which wasm accepts only
  after something like Unreachable. Today every kava function's `enter`
  holds `Trap_if Call_too_deep`, so its trap list is never empty and the
  Unreachable is always there.
- **Allows:** two unrelated facts agreeing by accident. Move or drop the
  depth check, and every such function stops validating.
- **Should be:** a valued body's tail follows from its result type, an
  Unreachable after a body that can't fall off, or Lower guaranteeing a
  final Return.
- **Bytes:** byte-identical only if the tail stays where it is for every
  function; F64_text, which ends in a value and uses no trap, must not
  gain one.

### 24. An array's room is computed twice, and its place found by position

- **Done 12-30, byte-identical (Steve: "go ahead with root 24").** In wasm
  and in x86, one function, room_of, gives an array's room from its own
  Set_array_global (its scalar and its items), and both placement
  (array_rooms) and initialization call it, so the capacity written and
  the room reserved can't differ. Each array is placed by its index in a
  table built from those same statements, not by its position in a second
  list: Lower's `arrays` field, which only restated the Set statements,
  is gone. The lookup is a Hashtbl.find over that table.

- **Where:** wasm.ml:729 and 708-714, 1055-1067. Placement reserves
  `reserved length` slots from Lower.arrays (some_scalar and length), and
  initialization stores `reserved (List.length items)` as the capacity,
  the width taken from Array_global.scalar. If either pair disagreed, one
  array would overwrite the next, with no trap and no validator error.
  Placement also finds an array's place by `List.nth places k`, so
  Lower.arrays must be in Array_global.index order, a third convention
  (Check.main_arrays keeps declaration order, and check numbers arrays in
  that order, check.ml:1916-1921).
- **x86 has the same shape:** `reserved` is defined twice (wasm.ml:192,
  x86.ml:244), and x86 uses it in placement (1372) and again when it
  initialises an array (831), and places arrays with `List.nth array_starts
  k` (2080). So the fix is one record per array global made in Lower and
  read by both backends, not a wasm fix. Steve 12-30: an array's room is
  the backend's own implementation decision, so the record stays in each
  backend; the fix is each computing it once, inside itself.
- **Should be:** one record per array global (scalar, length) keyed by the
  array, made in Lower, used by placement and initialization alike.
- **Bytes:** none, if the arrays' order is kept.

### 20. A message is identified by its text, and the set of texts is a second walk

- **Where:** wasm.ml:131-136. message_offset finds a text's offset by
  comparing strings along the module's messages, and fails at compile time
  ("wasm: a text the module's messages never list") when none matches. The
  messages are Check.texts (check.ml:387-419), a walk of the whole checked
  program that collects every text an emission might write: each trap's,
  each Expect's pieces, and a drawn line's start and separator. Lower
  passes the list through (lower.ml:727). write_text (wasm.ml:254-257)
  looks each text up as it emits it.
- **Allows:** an emission writing a text the walk didn't list, which fails
  only when that program is compiled. Today none does: the walk lists every
  trap's text whether a program traps or not (check.ml:408), and each
  Expect's and drawn line's pieces; lower's guard copy and inlining only
  duplicate statements check walked. The two lists of "what texts a
  program writes" (the walk, and the emitters) agree by hand.
- **Symptoms:** the guard arm over `string list`. x86's twin: strings as
  identity (Lea_message, place.Message, looked up by text at x86.ml:2078;
  layer 5's root 31).
- **Should be:** texts interned where they are emitted, a builder that
  gives each new text its offset as it is first used, or a message type
  (a trap's, an Expect's piece, a line's start) whose offsets are a total
  function. Either deletes the walk's job of predicting the emitters.
- **The fix deletes:** check's message walk (or its use here), and the
  failwith.
- **Depends on:** nothing.
- **Bytes:** none if the order of texts stays the walk's; else every
  module's data section moves. The home for the interned table is Lower,
  so wasm and x86 read one.

### 21. The module's function space is lists searched by equality

- **Closed 12-30, not asked for (Steve: "Yes, close root 21").** Root 1b had
  already taken the six List.assoc below; left were position's failwith
  and `List.nth places k`, neither able to fail. Computing each index from
  its type needs a rank function per routine family restating its
  enumeration's order, a second copy only a test would hold, and `Kava i`
  rests on Lower's numbering (root 1b's ground). No consumer asks for it.

- **Where:** wasm.ml:113-124 and 1065-1098. wasm_module keeps each routine
  family as an assoc list keyed by a finite type: digit_routines by
  signedness and channel, trap_routines by trap, push_routines by width,
  print_routines by channel; functions by Lower.Func.index. encode lists
  them in `defined`, finds each one's index with position (781-786,
  failwith "an index of something the module never lists"), and its body
  with List.assoc (1087-1092).
- **Symptoms:** the census's six partials in encode and defined_signature's
  one (List.assoc i functions, 778); `List.nth places k` for an array's
  place (1067); position's failwith.
- **Today:** none can fail. Each family lists every key of its type (every
  channel, trap and width), so the lookups are total in fact; every
  routine is emitted whether a program uses it or not. `Kava i` (778, 1092)
  is total for another reason: Func.index is an open int, and the lookup
  holds only because every function a call names survives in Lower's list
  (check's numbering keeps the reached ones).
- **Should be:** total functions over the finite types, a body for each
  routine and an index computed from the type (each family's offset plus
  the key's position in its enumeration), so no lookup can miss.
- **The fix deletes:** the six List.assoc, List.nth and position's failwith.
- **Bytes:** none.

### 22. Smaller shapes in wasm

- **The frame's tables are keyed by Lower's ints** (487-494): reads,
  pointers and variables, with read's "a value read before it is defined"
  (525) and pointer's "an elements pointer read before it is defined" (531),
  two census guard arms. Lower defines each value before its uses by
  emitting it there, so they guard Lower's order; layer 1's root 1 and
  layer 2's root 14 type the keys. Value, Header and Bounded share one
  table because they share Lower's one temporaries counter.
- **Bounded is aliased** to the integer it bounds (619, 622, 675): layer 2's
  root 12.
- **One read type for values and headers** (11): Element_address's index is
  a read, so its match must list Array_at, a header, as an index (832-835).
  The shared reads table's consequence; a value read with no Array_at and
  a header read with no Bits would split it.
- **The routines number their locals by hand:** f64_text's sixteen (305-306,
  declared at 416; each checked against its type, all right) and the
  others never go through `local`. The validator catches a wrong type, not
  two names given one number.
- **constant_given** is asked again here (595): layer 2's root 16.
- **Trap targets are found by a second walk:** with_trap_blocks (1025-1043)
  finds the traps a body uses with traps_in (793-810, every instruction
  listed), opens a block for each, and Trap_if then looks its depth up in
  scope.traps, failing "a trap its function's blocks never opened" (1001)
  if the walk missed one. It can't miss today: Element_address and
  Copy_elements, expanded at encode time, hold no Trap_if. Should be: the
  blocks carried down as encode descends, or the Trap_if's target fixed
  when the body is assembled.
- **instr mixes wasm's instructions with two of kava's macros,**
  Element_address and Copy_elements (104-105), expanded at encode
  (828-842). One type for two levels; every walk over instr must list
  both.
- **Locals are ints, their types a separate list** (declared, 491, and
  local, 506-510). A Local_get of an i32 local where an i64 is wanted is
  caught only by wasm's validator. Taste: wasm itself checks it.
- **kava_function.giving is an int of 0 or 1** (109, 700, 704), as the VM's
  leaves flag is.

### Layer 4's ranking

1. Root 23: the only one a plausible change (moving the depth check)
   breaks, failing validation of correct programs.
2. Root 24: a disagreement would corrupt memory silently.
3. Root 20, the messages, and root 21, the function space.
4. Root 22's smaller shapes.

Tools the review named: a mutation that deletes enter's depth check and
validates every module (root 23); and differential testing at each
integer type's edge values (least, largest, -1, 0) across the VM, wasm and
x86, which would settle every overflow arm mechanically rather than by
reading.

## Layer 5: x86

The census: four guards, eight guard arms, one boundary (Stack_bytes.of_int),
five bool matches, 15 partials, 51 bare fields and two `int_key` tables. The
q495 seeds from the 12-30 review of the last fifteen commits are read
here in the code; each holds as stated unless the entry says otherwise.
A cold review of this layer (12-30) found roots 32 and 33 and found no x86
emitted wrongly. It checked every overflow check, flags surviving
placement, reads_forwarded's and unread_dropped's soundness, the hint, the
calling convention, the frame's regions, the routines' buffers, the
encodings and the ELF header. Each claim was read in the code before it
went in.

### 32. A register's role has no type

- **Done 12-30 (seeds 1241 and 1242; Steve: "make the clash impossible by
  type"):** selection's fixed registers are `Fixed_rax | Fixed_rcx |
  Fixed_rdx`, Draw_line's and Expect's text writes and Expect's exit being
  routine calls (Write_text, Expect_failed); the routines are written in
  Routine_code over its own `Rax | Rcx | Rdx | Rsi | Rdi` and no xmm; the
  allocator's homes are `home` (R8-R10, R12-R15) and `float_home`
  (xmm2-7). So no home can be a register a routine, an implicit operand or
  a fixed operand touches, and placed's "a spilled operand beside a fixed
  scratch register" is gone (census guards 3 to 2). Per-routine inputs and
  outputs, and implicit operands in `uses`, wait for a reader: no pass
  tracks a fixed register. Bytes change: the two routines are in every
  executable.

- **Where:** reg (49) is one type for five roles: the allocator's pool
  (R8-R10, R12-R15, 954); the scratch registers (R11, Rsi, Rdi, 1145); the
  selection's fixed registers (Rax, Rcx, Rdx, and Rsi and Rdi in
  write_text, 391); Rbx, the call-depth counter; and the registers the
  routines use.
- **Symptoms:**
  - placed's guard "a spilled operand beside a fixed scratch register"
    (1174) exists only because Rsi and Rdi are both scratch and fixed.
  - uses (357-382) leaves out implicit operands: Cqo, Idiv, Div, Mul and
    Mul32 touch rax and rdx; Syscall clobbers rcx and r11;
    Store_dl_at_rsi reads rdx and rsi. Sound only because the allocator
    never tracks a Fixed register.
  - A float may be live across a routine's call (crosses_call, 1126,
    counts only calls of defined functions, 878-879), and an integer across
    any call. Right only because no routine touches the pool, xmm2-7 or
    Rbx: digits, f64_text, print_f64, push_routine and trap_routine use
    only Rax, Rcx, Rdx, Rsi and Rdi. A routine edited to use R8 would
    corrupt its callers silently.
- **Should be:** the routines their own instruction type over `Rax | Rcx |
  Rdx | Rsi | Rdi`, and the selection's fixed registers a type that leaves
  the scratch out (Draw_line's and Expect's text writes as routine calls).
  placed's guard at 1174 then has nothing to refuse.
- **Why it ranks first here:** the likeliest source of a future silent bug,
  with no guard at all.
- **Bytes:** none, if the routines' registers stay.

### 33. A remade constant is a virtual register

- **Done 12-30 (seed 1239; bytes change, as Steve allowed: "Bytes may
  change"):** a constant or a fixed array's elements is never a register.
  Selection keeps what it knows of a value (`known`, by Lower's index) and
  makes it into a register at each use that needs one, or uses it as an
  immediate or a static address where it can. Integer_remade, the Remade
  location and placed's and stored's two refusals are gone; the census's
  guard arms 8 to 6. Rematerialization first moved into selection, so a
  loop remade its constants on each read; restored 12-30 (seed 1245, Steve:
  "restore holding loop-read constants in registers"): a known constant is
  made once where Lower defines it, and the allocator remakes a temporary
  written once by Mov_imm or Lea_elements at each read when it spills it
  (the shape Makes), so its two arms on writing a remade value are back
  (guard arms 5 to 7), now an invariant of the allocator's own count.

- **Where:** `Integer_remade of int * remade` is an integer_virtual (210), so a
  virtual_register, so the types let it be a destination.
- **Symptoms:** placed's "a move into a remade value" (1162), stored's "a
  write to a remade value" (1187, root 27), and constants found by looking
  at a register's name: constant_bits (492) and element_address (499).
- **Should be:** a source operand type (a register, a constant, a fixed
  array's elements) that a destination can't take. It is upstream of root
  27.
- **Bytes:** none.

### 25. Code is a flat list of ops and marks, and its structure is rebuilt by search

- **Done 12-30 (CFG steps 2, 3, 5 and 6; seeds 1243 and 1244).** The
  routines' own label space was closed by Steve ("Yes, close the label
  spaces"): a label parameter on every code type, to stop a cross-entry
  jump that successors and the encoder's lookup already refuse. The steps:
- **Steps 2 and 3:** selection builds
  named basic blocks; forwarding, dropping and the allocator read them, and
  the flat list is made only for the encoder (shim_flattened). The
  allocator's intervals come from liveness over the blocks, its loops are
  the graph's back edges, and forwarding's "a loop's bound" is a back edge's
  block too: loop_bound, stretched and the tops table (its partial) are
  gone. labelled's guard went with step 5: a label is its block's place.
  The encoder's loops_of went with step 6: its loops are the blocks' back
  edges too, mapped to its units, so "loop" has one meaning (byte-identical,
  kava loops' listing included). New: successors' arm for a jump to a label no block has.

- **Where:** x86.ml:215, `('r, 'x) step = Op of instr | Mark of label`, the
  form of every block from selection to encoding (selected_step and
  machine_step, 220-221).
- **Symptoms:**
  - labelled (1925-1931) refuses a block that ends in a mark: "encode: a
    label ends its block, marking no instruction". marking (218) can build
    one, `marking label []`; no block does.
  - allocate finds each loop by pairing a Loop_exit with its Loop_top
    through `Hashtbl.find tops k` (1097-1100, a census partial).
  - Two answers to what a loop is: loop_bound (888-895) knows only
    Loop_top and Loop_exit, the allocator's loops; loops_of (1958-1970)
    treats any jump back to an earlier label as a loop, the encoder's,
    and so finds the runtime routines' loops too. Defensible, since the
    allocator never sees routines, but it is two homes for one word.
  - reads_forwarded's `clear` (984-995) scans marks to refuse forwarding
    across a loop's bound.
- **Should be:** a block a list of `{ marks : label list; op : instr }`, so
  no block can end in a mark and labelled's guard goes; or structured code
  (a loop a node holding its body) through selection and allocation,
  flattened only when it is encoded, so loops are read, not searched for.
- **Bytes:** none.

### 26. Each block's positions are computed twice, and a patch is found by its length

- **Done 12-30 (CFG step 5, seed 1244):** the encoder takes blocks. Settling
  places each entry once and resolves every inner jump to its displacement
  as it goes (a short one too far becomes near and the entry is placed
  again), so encode patches only places outside the code. `instruction`
  returns the bytes before the hole, the hole and the bytes after, so no
  patch is found by length. "A short jump out of reach" and the String.sub
  pair are gone. A jump to the block that follows, past any block that
  emits nothing, is not emitted: 58 programs' x86 shrink.

- **Where:** jumps_off_lines (1972-2032) places every piece to settle which
  jumps fit in a byte: each label's offset (label_at, 2017-2018) and each
  instruction's end (ends). encode (2036-2133) walks the pieces again for
  the labels (2068-2074) and patches.
- **Symptoms:**
  - "encode: a short jump out of reach" (2092) exists only because the
    two placements could disagree.
  - A Rel32 patch is taken to be the instruction's last four bytes
    (`String.sub bytes 0 (String.length bytes - 4)`, 2087), and a Rel8 its
    last byte (2090): `encoded` holds the bytes and the patch apart (1923),
    so the patch's place in them is a convention.
- **Should be:** settling resolves each inner jump's displacement, so a
  Rel8 carries its signed byte and encode patches only places outside the
  block; and an encoded instruction is its bytes before the hole, the hole
  and the bytes after, so a patch can't land elsewhere.
- **Bytes:** none.

### 27. Spilled operands are found twice, the second time with guard arms

- **Done 12-30 (seed 1240):** placed matches each operand's location once,
  as the instruction is mapped: a spilled one takes the next scratch
  register then and there, kept with its slot, and its reload and store
  read that triple. The "not spilled" arms, the length check and List.nth,
  the two List.assoc and the bool matches are gone (census: guards 4 to 3,
  guard arms 6 to 4, bool matches 4 to 2, partials 15 to 11). Scratch is
  handed out in the order mapped meets the operands, so 11 programs' x86
  differ. Running out of scratch is now the one arm on an empty list.
  Root 33's `known` table is a third int_key beside selection's two.

- **Where:** placed (1148-1201). `spilled` is a List.filter with a bool match
  on each operand's location (1171), and the float twin (1172). Each one is
  then matched again: reloaded (1178-1183) and stored (1184-1189) refuse
  In_register ("placed: not spilled"), float_slot_of (1190) refuses In_xmm, and register and
  xmm_of find a spilled one's scratch with List.assoc (1193, 1195, census
  partials).
- **Should be:** a filter_map that keeps each spilled operand with its slot,
  paired with its scratch register as it is chosen. The
  second match has nothing left to refuse.
- **The fix deletes:** the census's three guard arms over
  Allocation.integer and the one over float_location, the two List.assoc,
  and the bool matches.
- **Bytes:** none.

### 28. One slot type for four regions of the frame, told apart by arithmetic

- **Done 12-30, byte-identical.** The allocator hands out typed places: an
  integer spill is `Spill k` or `Argument k` (integer_slot), a float
  spill its own index, a saved register its own index, and `frame` counts
  the three regions. One group of functions (argument_at, integer_at,
  float_at, saved_at, frame_bytes) turns them into the encoder's numbered
  Slot and the frame's size, so no region's base is counted where it is
  made. `Slot` stays the encoder's form, made only by those functions.

- **Where:** `slot = Slot of int` (124). An argument is `Slot (-3 - k)`
  (argument_slot, 1024), an integer spill `Slot k` (1139), a float spill
  `Slot (slots + k)` (1142), and a saved register `Slot (frame + j)` (1213).
  One formula (slot_displacement, 1498) turns each into a displacement.
- **Allows:** a slot of one region read as another's; each region's base
  counted where it is made.
- **Should be:** `Argument of int | Spill of int | Float_spill of int | Saved of
  int`, the frame's layout one function from the counts to displacements.
- **Bytes:** none.

### 29. Operands wider than what they can hold

- **condition's Always** (105-119): Cmov Always is a mov (1684), Trap_if
  Always an unconditional jump, and every caller goes through
  condition_code's option (1400-1414). Parity exists only for
  Jump_equality. A jcc condition apart from "always" would hold it.
- **Bare-int displacements and shifts:** Lea_stack, Load_stack and
  Store_stack (174-175, 195) and Load_byte (198) take an int that reaches
  imm's invalid_arg (1480); Shr_imm of int (191) goes through Char.chr
  (1816). The same gap 0a12d70 closed for displacements' encoded forms,
  left open at the instruction.
- **The stack offsets, done 12-30, byte-identical:** Draw_line and Expect read their pushes
  back through stack_offset (where the k-th of n pushed values sits), and
  Draw_line shrinks the stack by its own list's length; Jump_equality's
  0x02 is short_jump_length beside short_code. f64_text's slot k stays: it
  names each slot once, in one place.
- **Stack offsets counted by hand:** Draw_line pushes x1..y2 and reads them
  back at 24, 16, 8 and 0; Expect pushes expected then actual and reads 0
  and 8; f64_text lays its scratch out by `slot k` arithmetic (1258-1260).
  Push order and offsets are two places for one layout.
- **Bytes:** none.

### 30. A jump, a call and a return are one kind of transfer

- **Done 12-30 (seed 1246):** flow names Branches_on_flags, a conditional
  Jump or Trap_if, apart from the other transfers (an unconditional jump or
  trap, Jump_equality's pair, Call and Ret), and erratum_units fuses a
  flags-setter only with a Branches_on_flags. Padding still treats every
  transfer as a jump. Bytes change in 95 programs, padding choices only.

- **Where:** flow (1909-1921): Transfers holds Jump, Jump_equality, Trap_if,
  Call and Ret alike. erratum_units (1950-1953) fuses a flags-setting
  instruction with any transfer after it.
- **Allows:** a Fused pair the CPU never fuses: a compare before a call, an
  unconditional jump or a return, and Shrink_stack (an add to rsp) before a
  jump. The cost is only a padding choice, but the type says something
  false.
- **Should be:** Transfers split into a conditional jump (which fuses) and
  the rest.
- **Bytes:** possibly, where a cmp sits before a call; same_bytes decides.

### 31. Smaller shapes in x86, most of them upstream roots

- **A read before its definition makes a fresh register, silently:**
  temporary (422-428) creates a virtual for any index not yet seen, where
  wasm's read fails loudly (wasm.ml:525). So x86 relies on Lower's
  define-before-use order with no guard at all, and on Bounded aliases
  (alias, 438) landing before the first read. Layer 1's root 1 and layer
  2's root 14; Bounded aliased at 695, 696 and 793 is layer 2's root 12,
  constant_given at 670 its root 16.
- **Messages by text:** Lea_message of a string (176, 391), place's Message
  (235), found with `Hashtbl.find placed t` (2078): layer 4's root 20.
- **Every routine emitted, found by equality:** the blocks list every
  channel's, trap's and width's routine (1364-1369), and locate finds a
  callee by `Hashtbl.find starts (Entry callee)` (2076); an array's place
  is `List.nth array_starts k` (2080). Layer 4's roots 21 and 24.
- **Integer and float twins throughout:** the selection's two tables
  (396-397), Allocation's two (908), reads_forwarded's two arms (999-1019),
  allocate's two of each (1090-1092) and scanned run twice (1128-1129).
  One structure over a kind would halve them, at some cost in GADTs.
- **The allocation's lookups** (918-922, the census's two guard arms) can't
  fail: allocate makes it from the very code it is applied to. Typing that
  takes a per-function key; low value.
- **run and loops are two entry points to one encoding** (2136-2137): kava's
  x86 command and its loops command (kava.ml:20, 31) each encode once,
  where one entry returning the image and its loops would do.
- **Two dead pieces, removed 12-30** (same_bytes held every program): Negate's
  Through_rax arm, which borrowed integer_code's Subtract (every Subtract
  arm gives In_place; subtracted now serves both), and Store_dl_at_rsi,
  which encoded the bytes Store_byte (Rsi, 0, Rdx) does.
- **Jump_equality's literal 0x02** (1772), the length of the jump it skips,
  belongs with root 29's hand-counted offsets.
- **Each id a fresh int from a mutable counter:** next_virtual and
  next_label (393-417). Labels are unique per selection, and each block's
  labels are its own table at encode (2068), so they can't collide.

### Layer 5's ranking

1. Root 32, the registers' roles: a future silent bug with no guard.
2. Root 33, remade constants as registers, which root 27 rests on.
3. Root 25, the flat code: three guards and the two answers to what a
   loop is, all from one shape.
4. Root 26, the twice-computed positions: the "out of reach" guard and the
   patch convention.
5. Root 27, the spilled operands: the census's guard arms here.
6. Root 28's slot regions and root 29's operands.
7. Root 30's transfers and root 31's smaller shapes.

Tools the review named: line coverage of x86.ml over the test programs,
which would show the dead arms and guards that never fire; and an
encoding table matching each instruction's bytes against every other's,
which would have found the duplicate store.

## Layer 6: Pascal

The census: no guard, guard arm, boundary, bool match or partial; 15 bare
fields. Pascal reads Check's tree, by Steve's design (root 13).

### 34. Pascal flattens Check's tree itself

- **Where:** pascal.ml:45-50 and 60-62. A `temporaries` counter numbers each
  intermediate value, as Lower's numbering does, and `into` gives each a
  Set. A range loop is Check.range_loop's (222-226), its `step` option
  handled again (225, layer 1's root 3). Pascal takes no lengths and no
  guard (221), so it is the one backend that runs a range loop exactly as
  written.
- **What it is:** the cost of root 13's design (two IRs), not a type gap.
  If Lower is ever split into a flattening pass and its optimisations,
  Pascal could read the first and drop its own.
- **Bytes:** none.

### 35. Smaller shapes in Pascal

- **slot is three int namespaces** (1: Local, Global, Temporary), named l, g
  and t in the Pascal it writes (289). A global array's reference is its
  index as a number, `Bits (Int64.of_int index)` (76), as in the VM
  (layer 3's root 17).
- **A function's body is matched in four arms** (246-253): layer 1's root 5.
- **The language's arithmetic is a fourth time in Pascal's runtime**
  (kava_runtime.pas: Add_narrow, Divide_signed and the rest, called by name
  from computed_text, 305-333), beside the VM's OCaml, wasm's and x86's
  instruction sequences. By design, each backend held to the others by the
  gate's oracles; the differential testing in q501 would hold the edges.

## Pass 1's ranking, across layers

A holistic cold review (12-30) read the whole audit and found that most
of the 35 roots come down to a few facts that one layer works out and
another trusts without a type. Fixed at their source, those make the
downstream entries trivial or delete them. Each claim it made was read in
the code before it went in.

### The facts that cross layers

- **A. Whether a valued function can fall off its end** (roots 5 and 23,
  part of 3 and of 17). Check finds "returns only at its end" after the
  fact with a retyping walk, then flattens it into four constructors; the
  VM turns it into a leaves flag, verifies it in read and guards it again
  in execute; wasm's validity rests on the depth check by accident, and its
  `giving` is a 0/1 int. Root 5's `'g tail` (Gives or Falls_off), carried
  through Lower, is root 23's fix too: wasm puts Unreachable after any
  body that can't fall off.
- **B. Which bounds checks are dropped** (roots 3, 12 and 15, and the
  backends' aliases): check stores the guard and the lengths, lower finds
  proofs by counter slot and keeps established facts by `nested`, each
  backend aliases Bounded to the counter. One memory-safety fact passed
  down as four conventions; designed as one ("a proof is a value, scoped
  by the code that dominates it"), or each fix is redone.
- **C. Layout, recomputed in each backend** (roots 20, 21 and 24, and
  parts of 31): each array's room and width, each message's offset, every
  routine's index. The home is one table each, made in Lower, read by
  wasm and x86.
- **D. The typing walk and the scalar index** (roots 2 and 4): one
  synthesising walk returns whatever the scalar index is, so building the
  walk on today's coarse index and then re-indexing does the walk twice.

### Invariants one layer sets and another assumes, with no type

- **Lower defines each value before its uses:** wasm guards it (read,
  "before it is defined"); x86 trusts it silently (temporary makes a fresh
  register, x86.ml:422-428).
- **Arrays keep declaration order** from check through Lower.arrays to
  `List.nth` in both backends.
- **Every routine is emitted,** which makes the routine lookups total.
- **The hoisting is the backend's:** Lower takes it as an argument and
  each backend declares its own (wasm.ml:1136, x86.ml:2135); the program
  doesn't record which it was built for.
- **An id's int changes meaning at each boundary:** a check slot becomes
  a Lower Slots key, then a Lower temporary, then a wasm table key or an
  x86 virtual. Root 1's fix stops at Lower unless roots 14, 22 and 31
  follow.

### Root 1, split by risk

- **1a, the frame allocator:** the inliner's twice-computed result slot
  and its positional argument lookup. The risky part, and small.
- **1b, a function's identity apart from its number:** deletes the dense
  renumbering and the `List.nth` over function numbers. Bytes none only
  if every function's final number is kept.
- **1c, typed maps everywhere:** the 97 `index` uses. The bulk of the
  work, with nearly no risk; roots 10, 11 and 14 then become near
  trivial.

### The order to fix them in

Steve 12-30 agreed to the end state and the cascade gating below ("I
agree with the essay"). Pass 1's first ranking (a real bug first, then
by risk and by what a fix deletes) is gone: it put a fact before the
foundation it is written in, and 1a then had to leave a same_scalar
guard.

**The end state.** Each fact is decided once, in the highest layer that
knows it, and lives in a type there. Lower carries the facts through and
adds only its own decisions; the backends and the VM read them and guard
none. What stays in a backend is its own: its layout (Steve's answer
below) and x86's registers and transfers. Done means no guard arm,
`invalid_arg` or `List.nth` below check defends a fact decided above it,
and an id's number is read only where a backend emits it.

**The order is being re-sorted by demand** (Steve 12-30: a
demand-driven approach; "yes, do the re-sort starting with Lower").
Each consumer's guards and recomputations, read from the symptom census
(cookbook:ocaml/survey_symptoms.shale) and the code, name the root that
would remove them; a root no consumer asks for is precision for later.
Lower is sorted; the backends, the VM and check's own analyses are next.
Done before the re-sort: root 19 (q516) and 1a, the frame allocator.

Behaviour changes, each its own commit: root 17's reference proof (.kvm
bytes), root 30 (possibly x86 bytes), q513 and q518.

**Gating a cascade.** One root is one cascade, landed as one series of
commits. Inside it the per-step check is the OCaml build (exhaustive
matches, warnings as errors); the gate and same_bytes run once on the
series' last commit, and the series is pushed together, so main never
holds half a cascade. A mechanical cascade is committed whole where it
fits one sitting. One that doesn't gets a named shim at the next layer
boundary, with its queue item in the same turn, moved down a layer per
commit and deleted at the bottom. One differential seed, and
mutations_killed on the layers touched, run after each root that crosses
layers, not per commit.

### Demand, by consumer

**Lower** (census 12-30: 1 guard helper, 10 guard arms, 7 id_index,
5 bare_field, 1 int_key). Its algorithms (numbering, constant folding,
reusing a bounds check, hoisting) ask for three things:

- **A typed environment from check's ids to Lower's bindings** (9 of the
  10 guard arms). `env.locals` and `env.arrays` are `Slots` maps keyed
  by a frame slot's int, so a lookup loses `'k` and gets it back with
  `same_scalar`: read (2), header, hoisted_elements and assignment, all
  through `mismatched`. The other four are a lookup finding nothing: a
  local, an array or an assignment's let read before it is bound. Demand:
  maps keyed by check's typed ids, whose find gives back the `'k` it was
  given (1c). The five scalar guards go; "not bound yet" stays, as one
  boundary per map: it is def-before-use, a fact a type would cost more
  than it saves.
- **A let kept apart from a const.** Check already types it:
  `Assign` holds a `'k Let_local.t`. Lower's env erases it into one map
  of `Bound_value | Bound_var`, so assignment matches "an assignment to a
  const" back out. Demand: lets in their own map, keyed by Let_local, and
  assignment taking one. It goes with 1c.
- **A proof that leads to its range** (1 guard arm). proved_at finds its
  range's record by `counter_slot = slot`, an int compare, failing with
  "a proof outside its range". Demand: B (roots 12, 3 and 15), the proof
  carrying what finds its range by type.

Not asked for by Lower: root 2's integer witness (Lower's only scalar
guards are the env's, which typed keys remove at any precision), 1b
(Lower only copies a function's number into its own Func, func_of), and A (Lower lowers
each of the four bodies its own way; to weigh again when wasm is
sorted, since root 23 is wasm's). Lower's id_index and bare_field signs
are its own numbering (temporaries, variables, constant folding's
keys): internal, and asked for by nothing below it.

**wasm** (census 12-30: 5 guard arms, 7 partials). Across the spine it
asks for:

- **A message named by identity, not text** (1 arm, root 20).
  message_offset searches the messages for the text a Print carries.
  The offsets stay wasm's (Steve's layout answer); what's asked for is
  that Lower hand over which message, not its text.
- **A kava function found by its id** (2 partials, 1b). defined_signature
  and encode find a function's body with `List.assoc` on Lower's
  function number.
- **A valued body that says it can't fall off** (no census sign, root
  23). The Unreachable after a valued body rests on every function
  using a trap. It asks Lower's Valued body to say how it ends; that is
  A's demand, in its small form, at Lower's boundary.
- Def-before-use (2 arms: read and pointer, Lower's values by their
  int): the same boundary as Lower's "not bound yet".

The rest is wasm's own: its module's function space searched by
position and `List.assoc` over routine lists (root 21, 4 partials and
1 arm), an
array's place by `List.nth` (root 24, its layout), and a trap its
blocks never opened (1 arm).

**x86** (census 12-30: 4 guards, 8 guard arms, 15 partials, 5
bool_match, 1 boundary). Nothing crosses the spine. All of it is x86's
own: placing spilled and remade operands (roots 27 and 33: 5 arms, 2
guards, 4 partials and 3 bool_match in placed), the allocation's lookups and the
scan's Hashtbl.find (4 partials, 2 arms), and encoding its flat code
(roots 25 and 26: a label ending its block, a short jump out of reach,
and 7 partials).

**The VM** (census 12-30: 1 guard helper, 25 guard arms). Nothing
crosses the spine. Twenty-one arms are `stuck` over the stack and 3
over a call's `leaves`, all facts read already proved (root 17's tree
decoder); one is an array reference that may be no array (root 17's
reference proof, a .kvm format change).

**Pascal** (census 12-30): no guard, partial or guard arm.

**Check's own analyses** (census 12-30: 2 guard arms, 5 partials). A
function found by its position: `List.nth` in reached and calls_itself,
`List.assoc` in the dense renumbering (3 partials, 1b). The inliner's
array lookup (2 arms, 1a's leftover: 1c and its typed parameters). Two
`List.combine` partials, both safe: one runs after the argument-count
refusal, the other pairs two lists made from one. Root 5's four bodies show as copies, not signs: every
walk's four arms.

### The demand list

Across the spine, by what each root removes:

1. **1c, typed maps (done 12-30, a witness minted once per Local and
   array, Steve's choice):** Lower's five scalar guards and its
   let-or-const arm, and check's inliner lookup. Asked for by Lower and
   check.
2. **1b, a function's identity (done 12-30):** a witness per Func, typed
   callees (1a's same_scalar gone), check's renumbering pass deleted for
   a number at emission (Inlined.number), and wasm's entries carrying
   their bodies (its List.assoc gone). Left: reached and calls_itself
   read call lists by List.nth at the declared index, which is the
   position in the checked program, now that nothing renumbers it.
3. **B, a proof that leads to its range (small form done 12-30):**
   proved_at finds its range by the counter's witness, not its slot.
   The full design (backends aliasing Bounded to the counter) has no
   census sign in any backend, so nothing asks for it yet.
4. **Root 20, a message by identity (done 12-30, byte-identical):**
   check's texts walk is gone; each backend's table is the texts its
   own code writes, ordered as the walk ordered them.
5. **A, in its small form (done 12-30):** a wasm body says how it ends
   (Falls_off, Gives_by_falling_off, Gives_by_return), and the
   Unreachable follows from that, not from the trap list. Lower.Valued
   already said a valued function never falls off. The full form (one
   body type in check) is asked for only by check's own copies.
   The VM asked for one more piece, which pass 1's census missed: its
   valued block guarded "returns on every path" with an invalid_arg.
   Done 12-31, byte-identical: Valued_returns_anywhere holds a
   returning_block, whose last step is a return or an if with both
   branches ending that way. Check builds it where it decides the fact,
   and the VM's match on it is total. Lower, Pascal and check's own walks
   read it back as plain statements (returning_statements).
6. **Def-before-use** (Lower 4, wasm 2) stays a boundary by design; an
   IR verifier in the gate (q501's list) would hold it.

Inside a backend, by size: the VM's decoder (root 17, done 12-30: .kvm
is a serialized typed tree, read by recursive descent; the VM's census
26 signs to 2, the reference proof with it); x86's placement and
encoding (roots 33, 27, 32, 25 and 26, done 12-30 as x86's CFG); wasm's
module space (root 21, closed 12-30, not asked for). Asked for by nobody: root 2's integer witness.

### Steve's answers (12-30)

- **Layout (fact C, roots 20, 21 and 24):** "if you mean Layout specifically
  in the sense of laying out bytes, you really do want each layer to do its
  own calculations here. It's not terrible if Lower does this, to be clear,
  but there is a judgment call here." And on step 8 (layout, in the first ranking): "Let's talk before you
  get here."
- **Root 7, the words per layer:** "Are the converters actually harming
  anything? We decided to split those for decoupling purposes." (No harm
  found: no bug and no guard traces to them; the cost is the converters
  themselves and parse's lists of keywords.)
- **Root 18, the VM's guard copy:** "drop".

### What pass 2 should look for

Pass 1's main finding is a pattern: a fact one layer computes and another
recomputes or trusts (the inliner's result slot, an array's room, a
block's positions, the messages, a loop, a function's tail, a proof).
Pass 2, after the approved fixes land, audits for it by name: each fact a
layer receives, and whether it recomputes it.
