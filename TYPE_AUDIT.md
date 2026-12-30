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
  `checking` (check.ml:1823-1832: `local`, `global`, `array` and `func`),
  each bumped by hand (`func + 1`, `global + 1`), and from `local`, the
  next free frame slot, threaded through step, steps, loop and looped_body
  (check.ml:1522-1655: `Local.make local`, `local + 1`, `local + 2`).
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
    (check.ml:1084-1085), and `local_slot l = local_slot counter`
    (by_counter, 1180-1183).
  - Int-built Hashtbl keys: fixed_length.global, reach.Passes' callee and
    slot, frame.Function_frame and array_key (1426-1520).
  - A function found by its position: `call_lists.from_each_function : int
    list list` read with `List.nth` (the census's `reached` and
    `calls_itself` partials, 2017-2026), and `inlining.callees` an `(int *
    callee) list` (2189, 2235).
  - A dense renumbering after inlining, there only to keep position and
    identity one (Walk_program_to_keep_only_the_functions_it_is_given_and_number_them_densely,
    2446-2562, its `List.assoc` a partial).
  - read_as_literal finds a global by `Global.index` (2569-2570).
  - The inliner renames slots by arithmetic on ints: callers_frame's `slot
    : int -> int` (2084-2097), and `Local.make (renaming.slot ...)` (2102).
  - **An inlined call's result slot is computed twice.** callee_body binds
    the value at `Local.make (parameter_count + binds statements)` (2193),
    and the caller reads it back at `Local.make (frame.slot (List.length
    arguments + binds statements))` (2365), each from its own arithmetic.
    If either changes alone, inlining reads a wrong slot and nothing
    refuses it.
  - **The inliner finds an array parameter's argument by position:**
    `List.nth renaming.arguments (array_local_slot parameter)`
    (2104-2113). That works only because parameter_of numbers both kinds
    of parameter by position (63-67, 80). Its three fallbacks are
    unreachable, and each hands back the parameter unrenamed rather than
    failing:
    - a Scalar_argument at an array parameter's place, which passed
      refuses (959-964);
    - a scalar that differs (root 2);
    - Choose_held, which arrays_held blocks first (2236, 2304).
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
  - the inliner's "scalar that differs" fallback (2112);
  - read_as_literal's fallback (2570);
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
  of its `body` (range_with_lengths_and_guard, 1408-1416), stored beside
  it.
- **Symptoms:**
  - Each rewrite of a body must recompute them, and two do (2177, 2385).
  - Others copy them unchanged: the proving walk rewrites an inner loop's
    body and keeps its guard (1342-1353), and read_as_literal rewrites
    `lo` and `hi` and keeps both (2632), though proof_of depends on what
    `lo` is (1398-1406).
  - Walk_fixed_loop_body_to_mark_each_range_loop_inside_as_fixed_outside
    overwrites `lengths` after the fact (1380-1393).
  - Guard keeps a copy of the counter taken from its Proof (161-163),
    which always equals the Range's counter.
  - range_loop.step is a `counter_step option`, None exactly when the
    body's last statement returns (229, 1369-1378).
  - A function body's "returns only at its end" form is found after the
    fact by a retyping walk (1689-1717, 1857-1888).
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

- **Where:** check.ml:521-578. operand_type, arithmetic_type and expr_type,
  and the operand_literal family beside them, redo the scope lookup that
  `operand` does (707-785). paired (839-854), declared_arithmetic (870),
  builtin_call (898-951), printed (1010-1020), Expect (1563-1574) and Range
  (1628) each dispatch on what the first walk says, then run the second.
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
  - function_body_lengths (1418-1424);
  - checked_items (1857-1888);
  - the reach walk (1484-1488), the call-list walk (2007-2012) and the
    numbering walk (2546-2558);
  - with_callee_if_inlinable (2333-2347), the inliner's func
    (2414-2425) and the literal walk (2646-2652);
  - downstream, vm.ml:212-219 and each backend's function match.
  - Each walk also takes a `values` closure to reach a Return's
    expressions (1160, 1472, 1989), and the returning record carries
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
    (refused at check.ml:1667), and a Let or Step can stand in the
    library (refused at 1922).
  - Const_each of binding (parse.ml:89) admits an array binding, which
    check refuses (1111); parse already refuses an array let itself
    (parse.ml:607).
  - Grouped (parse.ml:65) keeps parentheses, so check calls `bare` ten
    times (620-994).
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

- **Where:** a dozen walk modules (check.ml:387-417, 1067-1080, 1118-1178,
  1185-1245, 1259-1364, 1380-1393, 1430-1493, 1689-1717, 1948-2015,
  2028-2080, 2099-2185, 2446-2562, 2564-2664), each 40-120 lines,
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
- **Inlined.t is checked** (2666-2676): it hides nothing of what inlining
  sets up (dense numbering, no inlinable call left).
- **Func.parameters drops the names** its locals were made from, so
  checked_items zips them back with `List.combine parameters locals` (1840;
  a census partial).
- **Vocabulary.value_of** (vocabulary.ml:63-69) checks U8, U32 and U64
  against their range by Unsigned.make's `invalid_arg` (the census's
  boundary), but truncates I32 silently with `Int64.to_int32`. Every
  caller passes bits in range (check.ml:586, 607, 1370; vocabulary.ml:71,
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
