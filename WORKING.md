# Working on kava

How kava is built: Steve's standing calls and the order of work. This file
grows as Steve decides; nothing is written here ahead of a decision.

## A research language

Steve, 12-26: "One thing to understand about kava is that is a research
language, so I reserve the right to make rules kind of on the fly." A rule
here holds until Steve changes it; a change lands as a commit that names
it, with the tests that held the old rule changed in the same commit.

kava and Shale are complementary (Steve, 12-26: "I've been enormously
happy with shale, so it should influence our language design to some
degree. I also want Shale and Kava to be somewhat complementary."). Shale
is for one-off programs and short scripts in the Linux shell, so it
favors convenience; kava is for long-running, fast programs such as
animations, so it plays nice with the browser, and may one day have GPU
features.

## Types determine everything

Steve, 12-26: "the one thing we absolutely need in WORKING.md is the mantra
that "Types determine everything." We **have** to get the types correct." And: "the most important message is
to always be thoughtful about shapes." The principles below come from
what other OCaml compilers learned (Steve 12-26):

1. **A distinct type per phase.** A phase's output type holds exactly what
   that phase knows. A tree is never filled in over time: no field is an
   option waiting for a later phase, and no phase parameter marks a tree's
   stage.
2. **Facts live on the node.** A source position is for messages alone,
   never a key into a table of facts.
3. **Names resolve to unique identifiers.** After resolution nothing
   compares names by spelling.
4. **Errors are a closed variant, rendered at the edge.** A refusal is a
   constructor carrying its data; its text is a printer's.
5. **Each target has a typed model of its machine, then an encoder.** The
   wasm module and its instructions, x86's instructions and the VM's
   opcodes are each a precise type; turning them into bytes or running
   them is a step of its own.
6. **Machine integers are machine integers.** A value of kava's `i32` or
   `i64` is an `Int32.t` or an `Int64.t` in the compiler, never OCaml's
   63-bit `int`.
7. **Make illegal states unrepresentable.** Where a type can't say an
   invariant, a small module with an abstract type and one constructor
   function holds it.
8. **A caution: fancy types cost.** GADTs and mutable inference machinery
   are powerful and hard to read and change; plain variants and a checker
   that infers nothing come first, and anything fancier needs a reason.
9. **A pass that gets complicated means a missing type.** When a pass
   juggles two shapes at once, the next layer is due, and its commit names
   the fact.
10. **Data varies by program; semantics hold on every machine; conventions
    vary by machine** (12-26: "yes, reword principle 10 that way"). A fact
    whose value can differ between two valid programs is data, and travels
    in the checked record. For any other fact, ask: if one backend chose
    differently, would any program's behavior change (what it prints, its
    trap messages, its exit status)? If yes, it's the language's meaning,
    and lives once, above the backends (in check, the layer that reads parse's
    tree and hands the targets the checked record, today). If no, it's that
    backend's convention, and lives in its own definition; a convention may
    never change a program's behavior. A thought experiment: a Python
    backend would implement every semantic rule and inherit none of the
    other backends' conventions.
11. **A type change is an opportunity, not friction** (Steve 12-27:
    "Don't treat changing types as friction; it's an opportunity to make
    the code better. We are trending toward "fatter" backends, but that it
    is a good thing within reason."). A target's machine model may carry
    pseudo-instructions, constructors its machine lacks that its encoder
    expands, when their fields say what an operand must be: wasm's
    `Element_address` takes where the elements are, never a bare address.

## Steve's standing calls

- **Compilers should be easy** (12-28, after a diff review found a simpler type shape: "That should be a constant theme in the development of this compiler. My thesis on compilers is that compilers SHOULD BE easy. If you get the type shapes mostly sane, the whole problem is just that there's a lot of surface area to fill in. But each function should be simple. There are gonna be some tricky problems along the way, but even there, the trickiness can often be resolved by striving for simplicity."). A function that is hard to write or read is a sign that a type shape is wrong. The fix is a better shape, not cleverer code, and every review looks for one.
- **No holes: a type fits everywhere its kind fits** (12-27: "As we get
  deeper and deeper into the types, we can't have holes. Floats should be
  able to fit in naturally in every place that int types can, including
  the places where we allow arrays. Trig can wait. The principle that
  programs drive features still stands, but that doesn't trump the fact
  that our subset languages need to be mostly coherent. You can do this in
  multiple commits; I don't object to that. But we can't have sin() before
  we're able to pass floats as parameters! That would be absurd."). A
  program motivates a type; the type then goes everywhere its kind goes,
  before anything is built on it. f64 goes wherever the integer types go:
  `let` and `const`, globals, parameters and returns, arrays (`f64[]`,
  their literals, elements, pushes and array parameters), assignment,
  comparison, `expect`, `?:` and printing. What stays integer is what
  counts or measures: an index, a length and a range's bounds. A type may
  land in several commits, but no feature built on it (trig on f64) starts
  until it is whole, and a refusal of the new type where its kind fits is
  never a resting state.
- **A walk of the tree is a module named for its work** (12-27: "all tree
  walks should have some common structure and start from the same place";
  "Doing five separate tree walks is actually cleaner than a single walk
  where each node does five different tasks. What I want to really avoid is
  actually redundant walks"; "I would use quite long names for tree walking
  functions. Their name should indicate that they're kind of expensive and
  doing real work"; and of the first such name, "almost absurdly long, but it
  could not be more clear"). Each walk of a tree, the checked one or the parsed one, is a module
  `Walk_<root>_to_<what it does and returns>`, written as a sentence. It has one
  entry point, `walk`, and its levels in this order, those it reaches:
  operand, argument, array_expr, arithmetic, expr, comparison, step, looped,
  statement, top. A walk answers one question. A second walk answering a
  question another already answers is the smell. A helper that reads one
  node, or a node's last step, takes no `Walk_` name, and nor does a fold
  over a block's statements and its loops' items that never reaches an
  expression (counting the locals a body binds, say).
- **Types don't convert until kava has the function** (12-27: "Err on
  refusing. When widening is available, always do to_u64 or similar.
  Everything else is driven by demand. We can have to_f64 for all int
  types, even u64 (it's a special case where it's so close to being valid
  that we don't need to get nitpicky)"; and "round_to_i64, ties to even,
  trap on NaN"). Between two types there is a `to_T` function when the
  conversion always works, a function named for its meaning (`round_to_i64`)
  when the result is a different semantic version, and nothing when the
  conversion is nonsense; anything without a function is refused. Functions
  of one family land together, in one spelling (12-27: "all the integer
  widening functions should be written at the same time with the same
  spelling conventions"). INFLUENCES' conversions line lists what is built;
  every other conversion waits for a program that needs it.
- **kava's arrays never gain pop** (12-27: "I'll make the ruling now that
  kava-native arrays will never gain pop. When we need special data
  structures like deques, we will write them without sugar."). A length only
  grows, so a fact about an index that holds before a loop's first pass holds
  on every pass: the range proof and a range loop's guard both rest on it.
- **A fresh start, built in columns from day one** (12-26). kava-compiler
  carried too much debt to keep building on ("The amount of debt in
  kava-compiler is just too overwhelming and confusing"), so kava starts
  again here. kava-compiler stays as a reference to crib from carefully
  and with discipline; nothing comes over without a design of its own.
- **A race's two programs are equivalent first** (Steve 12-28: "The first thing we do when we race kava vs. roc is to ensure that the programs are equivalent as possible"; and, after rocco's Roc twin was found using records while kava's used parallel arrays: "Before we race Roc on records, we need to race Roc with Roc not having records in rocco."). A Roc twin uses only the data shapes its kava program can: while kava has no records, the twin has none either, and it holds its numbers as kava does (parallel arrays at a stride, scratch where kava has scratch). A twin moves to a new feature in the same commit its kava program does. Every race report says where the two programs still differ.
- **Inlining strikes the mainstream balance, wasm and x86 only** (q440, 12-28). Steve: "We want the same balance as most programming languages use... For the races, we should be alert to any time we inline a function that Roc does not. Even if it's fair for us to do it, we need to acknowledge it." A function is inlined when it does at most 45 operations (LLVM's default threshold of 225 at its cost of 5 an instruction), set once and never tuned per program. Being called from one place is no reason by itself (Steve, after measuring: "I'm generally skeptical of aggressive inlining... function calls should be cheap unless you're in a really hot loop"; "go with small functions only"): a call made once costs nothing worth saving, and on V8, which optimizes a function only from its next call, it moved hot loops into code that never tiers up. A function holding a loop isn't inlined either: its call is paid once a loop, not once a pass, and fib's addInto, inlined into steps, measured 13% slower on x86 and 4 times slower on V8 as users run it (q455). Nothing on a recursion's path is inlined (Steve: "I would consider starting with just excluding all recursive functions from inlining paths"), so the 1000-call depth limit stays exact. The VM and Pascal take the program as written (Steve: "We generally want our VM to be the backend that does the most straightforward 'interpretation' of what the user wrote. Likewise for Pascal."). Check gives two types: the checked record, and an Inlined record only check can make, which wasm and x86 take (Steve: "ack, accept the two types").
- **Pascal is a fourth backend that may lag** (12-28: "You can treat the
  Pascal backend a bit differently than the other three. You can have a
  pascal_backend directory with its own scripts to run pascal. We want to be
  able to let Pascal lag the other backends periodically, so we'll run its
  gates on a more ad hoc basis."). Everything Pascal lives in pascal_backend/,
  with its own gate held to the same oracles; the one gate builds it and lints
  it but never runs it, so a lagging program is a finding, not a red gate.
- **A column runs end to end on all three targets.** A column is one
  feature, motivated by one program, built through every layer before the
  next starts (the opposite of finishing a layer first). The targets are wasm,
  x86 and the VM's opcodes; the language of the compiler is OCaml.
- **Types grow column by column** (12-26: "Yes, we need to grow column by
  column. The row-by-row philosophy simply didn't work out once we hit the
  middle layer."). Each layer's types hold only what the built columns
  need: a family with no column has no constructor.
- **A new type constructor composes with every type there is** (12-27,
  after `i64[]` landed as kava's one array type: "When we introduce arrays,
  we can't go column by column adding back in each integer type one by one.
  We need natural composition of types."). "Nothing the program doesn't
  need" stops new facts; it never narrows a new way of building types to
  fewer types than already exist. Narrowing one is a special case, and a
  special case is Steve's call.
- **Arrays are defined on three axes** (12-27): read-only vs. push/growth;
  "value vs. reference elements is pretty fair"; and "yes, where an array
  lives is a third axis". Steve's bar: "I would say arrays were properly
  defined if you refused arrays of arrays very clearly but got everything
  else right." On reassigning and returning arrays: "just clearly refuse
  them for now." So in every position a type can take, `T[]` works as any
  type does there or is refused by a message that says why; the refusals
  are parse's and check's refusal variants and their test programs.
- **The layer rule, enforced by dune** (12-26: "yes, carry the layer rule
  over with dune enforcing it"). Steve, 12-22: "Each layer transforms
  values of one OCaml type into values of the next layer's input type.
  Each layer should produce literally a value of a single type. That type
  might be a record of a tree and a couple lookup tables, but it should be
  a type. Even at edges. The input to the compiler has a single type that
  is a string of characters. The output of the compiler is a string of
  bytes. Every layer is a big function that converts a value from one type
  to another." And: "the whole concept of layers forbids reaching across
  layers". Each layer is a dune library whose only dependency is the layer
  before it, so a reach across layers fails the build.
- **Expected outputs are written by hand; one gate holds all three
  targets to them** (12-26: "yes, hand-written expected outputs, one gate
  for all three"). A program's expected output is written by a person who
  knows what the program means, never captured from a run; the gate runs
  it on wasm, x86 and the VM and holds each to it byte for byte.
- **Performance is tuned from first principles, one layer at a time** (12-27,
  the fib race). Steve: "I would obviously first look at the real hot
  loops and see what is happening. When we start making fixes, we want to be
  super careful about which layer we touch." A backend's choices stay in
  that backend; a fact about the program goes higher, once, for every
  backend. "If we get a clear win on the x86 side, immediately go to wasm and
  try to get the same win there", unless the win is about the machine
  alone. "It's totally fair for us to just try to produce roughly the same
  instructions that Roc does", then win from fewer constraints; no SIMD or
  "fancy math tricks" for fib. "Instructions" are what a backend emits (wasm
  instructions, x86 machine instructions, VM opcodes). How a change is
  measured, and what to trust, is benchmark_tools/TOOLS.md.
- **Where we lead is the bar; the repo keeps no benchmark history** (12-27:
  "I don't want copious amounts of history in our repo. Especially for
  benchmarks. Especially for x86, which we're winning now, I want us to just
  say that's our bar now. We don't want to regress."). benchmark_tools/perf_bar.tsv
  holds each figure's current value, replaced in place; a change that makes
  one worse says so in its commit, and git keeps what it was.
- **Cruft costs more than building; nothing is pending** (12-26: "Resist
  the temptation to have "pending" at all. You vastly underestimate how
  much more costly cruft is versus building. Cruft weighs us down over and
  over again. We should not have build stuff that is pending. We should not
  quasi-retire stuff. We should not have ratchets like 37 out of 53
  passing."). Every test passes, and every test states what kava is.
  There is no test of a gap, no folder of tests waiting on a column, and
  no count of passing tests. A test whose reason ends is deleted in the
  commit that ends it. Some tests are cheap and meaningful for the
  project's whole life; Steve, on the lexer's oracle: it "will probably
  remain intact for the duration of the project, because it's so
  inexpensive. And it's useful for any bugs in the lexer to cause fast
  failures."
- **No comments in OCaml; comments in kava test programs** (12-26: "yes,
  no comments in OCaml. Let's allow comments in kava test programs from
  day one. I think that's the right balance."). Steve, 12-18: "A module's
  contract is its types." There are no debt markers either: what isn't
  built is refused by name. A lint holds it from the first commit.
- **Only the layers a column forces** (12-26: "yes, only the layers j = 11
  forces"; j11 is the first column, a program that prints `j` as eleven).
  Steve, 12-21: "The ideal compiler holds things that are the
  same in the same structures up until the point we need to diverge." The
  first column has text to tokens, tokens to a tree, the tree to one
  checked record the three targets read, and one library per target. A
  layer is added only when a column meets a fact that needs it, and the
  commit that adds it names the fact.
- **The checked record holds intent; each target decides** (12-26: "yes,
  the record holds intent, each target decides"). Steve, 12-17: "The
  middle layers should have a common representation of the programmer's
  intent as expressed in kava. The wasm and x86 should make quite
  independent decisions of how to turn this into machine code. There will
  be some places we need to compromise here, but don't immediately accept
  compromises." The VM is the third target and decides as independently.
  The record holds no field for one target's sake: a fact a target needs
  is stated about the program.
- **Where shared facts and shared code live: case by case, for now** (12-27,
  after the holistic review of the fib race's first ten tuning commits). A lean, not a rule: "we are still making
  case-by-case decisions this early in the game." Steve is "somewhat
  skeptical we actually need" a shared IR between check and the backends,
  and would "tend to favor ... sharing code between wasm and x86 for
  certain operations instead of lifting them to higher layers." Code shared
  by two backends doesn't break the layer rule (Steve: "It's more about
  layers reaching up 2+ layers being a problem"), as a backend reading
  parse's tree past check would; how dune admits such a shared library is
  settled when the first one is needed. On the VM: "We don't
  want the VM target to automatically veto lifting (i.e. some facts should
  be lifted even if VM ignores them), but it should be a smell if the VM
  ignores a fact." One test to try, not yet adopted: a fact worth lifting is
  one the VM could at least assert at run time, even if it gains nothing
  from it. A "fact" the VM couldn't even state may be a backend's decision
  in disguise.
- **Refuse what makes no sense** (12-26, on the empty program: "Refuse
  it. We err on refusing non-sensical programs. An empty program that
  gets accepted opens up a lot of pitfalls."). When kava could give a
  doubtful program a meaning or refuse it, it refuses.
- **A refusal is permanent or provisional** (12-26: "we do want to
  distinguish permanent refusals from provisional refusals. We could have
  `let` inside of loops for kava when we have a motivating program for it.
  Until we do, and especially until we actually support it, we refuse it.
  But don't over-calibrate this in the future. When in doubt, ask."). A
  provisional refusal holds until a program motivates the feature; a
  permanent one is what kava is. When it isn't clear which, ask.
- **Mainstream conventions by default, for now** (12-26: "Until we get
  deeper, mainstream conventions should mostly be our default. Most
  mainstream languages protect against stack overflows but allow for
  infinite loops."). So a recursion past the depth limit traps, and a loop
  that never ends runs on.
- **Explicit over convenient** (12-26: "yes"). Steve, 12-10: "I prefer
  explicitness over convenience." No polymorphic variants; each family is
  a closed variant; the fragile-match warning (4) is an error in every
  library's flags (the root `dune` file), so a new constructor in a later column makes the build
  name every match that must decide.
- **`const` and `let` each say what is true** (12-26, choosing Zig's
  rule with JS's spelling: "I agree with the zig approach"). A `const` is
  never assigned again, and a `let` must be: a `let` that nothing
  assigns again is refused, so each binding has one right word. `const`
  holds the binding, not what it refers to; whether an array's contents
  can change waits for ownership. Steve: "The advantage of const/let in
  JS is that you can state clearly that a value never changes with
  `const` and thus freeze that intent in a program." And: "We don't mind
  inconveniencing agents with a slighly unorthodox rule here, as long as
  the rule is coherent."
- **Each column brings a playground program** (12-26: "yeah, that's a
  good idea. We should be able to have some nice little programs before
  we get to the canvas-based stuff.").
- **Programs drive the columns** (12-26: "yes, programs drive the
  columns"). Steve, 12-15: "If none of our benchmark programs or
  playground programs or soccer/campfire/queens examples motivate the need
  for a JS feature, we should be highly skeptical of it and just refuse it
  for now." And 12-18: "Kava must solve every problem JS solves, just not
  in every way JS solves it." Each column is named for the program that
  motivates it and builds only what that program needs; fib's needs set
  the order after the first column. A new type is the exception the
  standing call "No holes" makes: its program motivates it, and the type
  then goes everywhere its kind goes. GOALS.md holds the programs.
- **Programs live under kava_programs/, flat, each beside its oracles**
  (12-26: "yes, start flat for sure. Certainly the playground should stay
  flat."). A program's oracles sit beside it, so they move and go
  together, and the gate finds a program without its oracle or an oracle
  without its program. README.md names the folders and the oracles.
- **Test programs are sized to stay stable; tests come first** (12-26:
  "We always want to think about the granularity of our corpus programs.
  If programs get too big, they create lots of churn. Tons of tiny
  programs means gates start getting slow with too many kava
  compilations. A well-structured integer program should stay mostly
  stable." And: "We want a bit of a test-first mentality in our
  language."). A design note names the target program that will run
  soon; a test program for one feature family is mostly plain
  statements, so it isn't conflated with other features.
  A trap ends a program, so each trap is a tiny program of its own, named
  for it (12-26: "let's be thoughtful about naming here. I think our tiny
  programs should all be of the form `trap_foo_bar_baz.kava` or
  similar.").
- **Every column gets two cold reviews** (12-26: "yes, cold reviews of
  types and diffs for every column"): one of its types before any code, one
  of its diff before the commit. The reviewer is a read-only agent; the
  writing, the gates and the commits stay with the session. Its first
  question is whether the change builds anything the column's program
  doesn't need. The brief is below.
- **A column's program reaches Steve checked.** Before Steve sees a
  proposed program, the session compiles and runs the part kava already
  accepts, so a rule kava holds today (such as `range` refusing two bare
  literals) never surprises the proposal.
- **One fast gate, no ceremony** (12-26: "Yes, avoid gate ceremony."). One
  Shale script, `quality_assurance/gate.shale`, runs before every commit
  and push. It checks what the standing calls name, and each `ok` line it
  prints names one check; every program, refusals included, is held to its
  hand-written oracles on all three targets and on the playground page's
  wasm. There are no tiers, no
  stamps and no required lines in a commit message, which says what
  changed and why. Every gate result reported to
  Steve carries the gate's wall time (12-26: "develop the habit of
  reporting gate wall time to me").
- **Work on main** (12-26: "Always work on master by default."; then,
  on GitHub's default branch: "you can keep it main, I don't really
  care. I forgot GH changed the default.").
- **Pull the andon cord** (12-26, from Toyota's line: anyone who sees a
  defect stops the line). Anyone working on kava may stop the work in
  front of them the moment something is wrong: a gate result that
  surprises, a fact found living in two places, a type that can represent
  nonsense, a slip in process, or a call of Steve's that the work seems to
  contradict. Pulling it is never a failure; letting a defect travel
  downstream is. The line restarts only after the root cause is fixed, or
  turned into an enforcement (a type, a gate, a lint), so the same defect
  can't come back. A cord pulled for a question goes to Steve as one
  question; a cord pulled for a defect is fixed in that same turn, or
  queued before anything else moves.
- **Check in at will, block only without a clear path** (12-26: "You can
  check in with me any time but you don't have to block on me when you
  have a clear path."). Within a column the session sets its own
  milestones.
- **A column first works, then gets polished** (12-26, on j11: "For j11
  itself we won't build up much tech debt, but once it's working, we will
  try to polish everything.").
- **Nothing premature, careless or speculative** (12-26: "We can't do any
  work prematurely, carelessly, or speculatively."). Documents and test
  programs are added when a column needs them.
- **The directory organization is thoughtful** (12-26): each folder is
  decided when something first needs it.

## The implementer

Steve, 12-26: "I want to try to delegate the write part of arrays to a sub agent. We need to make sure they have everything they need, and then you will be responsible for the final review before I see it." 
- **It starts only after the types note has had its cold review and Steve's answers.** The note is its contract: what the note doesn't name isn't built.
- **Its brief gives:** the note; what to read first (this file, README.md, INFLUENCES.md, the last column's commit as a worked pattern, the layers); the box's Shale-only shell, the gate and the commands; the oracle rule (every `.out`, `.refused` and `.trap` written by reading the program, with a one-line derivation each in the report; a playground target's new first refusal found by reading its source); its limits (writes only inside kava, never commits or pushes, removes its scratch, stops and reports rather than improvising when the note is wrong or silent).
- **Its report gives:** every file changed, the oracle derivations, every departure from the note and why, and its doubts.
- **The brief is assembled, never written from memory** (q415; Steve 12-28: "When you delegate a task, if the work you get has gaps, take the time to figure out why and modify briefs or ask the sub agent what wasn't clear."). `shale quality_assurance/brief.shale role=implementer column=<name> note=<path>` writes the brief from this section; the agent's prompt only names the file. A gap in the agent's work is first a finding about the brief: ask the agent what wasn't clear, then fix this section or the script.
- **Then the session** reads the whole diff, re-derives the oracles, sends the diff to the column's cold reviewer, folds in the findings, runs the gate, and commits and pushes. Steve sees the column after that.

## The review brief

Agreed with Steve 12-26: "We really want to get that right."

### How it runs

- **Two reviews a column.**
  - **The types review** comes before any code. Its input is a short note: each layer's types the column adds or changes, the program that needs each constructor, and the illegal states each type still allows.
  - **The diff review** comes before the commit. Its input is the staged diff.
- **One reviewer per column.** It is a read-only agent, started by the types review's brief and sent the diff review's (`brief.shale role=types_review`, then `role=diff_review`, each with the session's filled slots; the diff brief goes to the same agent by message). It writes nothing and commits nothing, and it never runs the build or a gate (Steve 12-26: "No, do not have reviewers ever running gates. That's another area where agents tend to get very inefficient.").
- **It reads everything carefully** (Steve 12-26: "The agent needs to read everything carefully."): the program, the note and the code, in whatever order.
- **Each finding is three things:** the symptom, the fact that was wrong, and where that fact lives.
- **A fix that would add a copy of a fact** goes to Steve as a question, not into the commit.

### The brief's slots

The session fills each slot. The reviewer answers slot 1 before anything else.

#### 1. Nothing the program doesn't need

The column's program is named, in full. The reviewer lists every constructor, field, function, module, file, folder, test, oracle and doc line the change adds that this program doesn't use. Each one is a finding. So is anything shaped for a later column ("room for", "ready for"), whether a general mechanism with one case or an option nobody sets.

The other way round is a finding too, with no exception: a new type constructor that takes fewer of the existing types than exist (an array of one integer type when there are five), or a new type that doesn't fit everywhere its kind fits (an f64 that can't be a parameter or an array's element). Steve's standing call "No holes" rules it out.

#### 2. Simplicity

- Does each fact the change touches live in one place? Name any fact with two homes: code and a doc, two lists, a type and a table, a check that compares two copies.
- What did the change delete? A change that only adds is suspect until the brief says why nothing could go.
- Is there a simpler shape that meets the same need? For example, a variant in place of a flag, or a total match in place of a list a caller must remember. Name any function in the diff that isn't simple, and the type shape that would make it so (the standing call "Compilers should be easy").

#### 3. The layer rule

- Does each layer take one type and give one type?
- Is each layer a dune library whose only dependency is the layer before it?
- Does any layer read anything but its input?
- Does the checked record hold a field for one target's sake, or a target's choice instead of the program's intent?

#### 4. The types

- In the types review: for each type, list the states it can represent that the program can't mean. Each such state is a finding, unless the note says why it stays.
- A polymorphic variant, a catch-all arm over our own variant, a `bool` or `option` field standing in for a variant, or a string where a closed type belongs are all findings.

#### 5. Names and places

Steve 12-27: "A fib program should say fib! Also, I originally set a plan to have benchmark program in a benchmark directory. Let's please be mindful of directory names and file names. We need to add that to the review brief. I shouldn't have to babysit names and directory organization."

- Every file, folder, function and type the change adds, moves or renames: does its name say what it is, in the words the project already uses? A fib program's name says fib.
- Does each one sit where the plan or the README puts things of its kind? A benchmark program goes in the benchmark directory, not with the test programs.
- Is a twin named like its twin? A kava program and its Roc twin share their name, and the extension says the language.
- Does a Roc twin use any data shape its kava program doesn't (records, tuples, tags, nested lists)? Name each one: the standing call "A race's two programs are equivalent first".
- Does a new walk of the tree follow the walk convention in Steve's standing calls, and does it answer a question no other walk already answers?
- A change that adds or changes a walk gets a holistic review of every walk (Steve 12-28: "any review of walks needs to re-visit the other walks to make sure we're not causing drift or wasting resources"). Re-read all the `Walk_` modules and their callers. Two walks answering overlapping questions is drift. Two that cover the same tree where one would do is waste. A walk invoked where its answer isn't needed, or more than once for one answer, is waste too. Check where each walk is invoked as closely as what it does.
- A name or place that's merely tolerable is a finding too. Naming is the reviewer's job here, not Steve's.

#### 6. The tests

- Every test passes and states what kava is. A test of a gap, a waiting test, or a count is a finding.
- Each expected output was written by hand. The reviewer checks each one against the program's meaning, by reading the program, not by running anything.
- Each oracle sits next to its program, and nothing is orphaned.
- Each playground target's expected refusal names the right place and the first thing kava doesn't recognize.
- A test whose reason has ended is deleted in this commit.

#### 7. The fact behind it

The brief names the column's program and the standing calls the change applies. Any part of the diff with no fact behind it is a finding.

#### 8. What came from kava-compiler

The brief names anything cribbed from kava-compiler and the design that justifies it here. The reviewer flags any structure that resembles kava-compiler's without that design, such as a Roc-era shape, a bridge or transition artifact, or a copied list. Resemblance alone is no defect. Copying without a design is.

#### 9. Read first

The files and functions to open, in order, and for the diff review the commit's diff.

#### 10. Known unknowns

Written before the code and revised after it with the surprises. The reviewer says which ones the change answered, and how.

#### 11. Out of scope

What not to report, and why. For example, a later column's needs (slot 1 already makes them findings when they're built, never when they're absent).

#### 12. How to report

Most severe first. Each finding is the symptom, the wrong fact, and where the fact lives. A finding whose fix would add a copy is marked as a question for Steve. The review ends with the findings, never with a count or a score.
