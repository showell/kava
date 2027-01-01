# Working on kava

How to work on kava, for the agent doing the work and for the people
steering it. Each rule below states what holds, then why, then the call of
Steve's it rests on. The rules hold until Steve changes one: kava is a
research language (Steve 12-26: "I reserve the right to make rules kind of
on the fly"), so a change lands as a commit that names it and changes the
tests that held the old rule. Nothing is written here ahead of a decision.

The other documents:

- **README.md** says where everything is: the folders, the programs and
  their oracles, the gates and the tools.
- **GOALS.md** names the programs kava means to run.
- **benchmark_tools/TOOLS.md** says how speed is measured and what to trust.
- **INFLUENCES.md** says which language each built feature comes from. It
  is for people writing kava programs and for the curious, not reading
  needed to build the compiler; an implementer adds its line when a
  feature lands.

## 1. What kava is for

**Long-running, fast programs that live in the browser.** kava is for
programs such as animations, so it plays nicely with the browser and may
one day reach the GPU. Shale, its complement, is for one-off programs and
short scripts in the Linux shell, so it favors convenience (Steve 12-26: "I
also want Shale and Kava to be somewhat complementary.").

**Programs set the priorities; every column leaves a coherent language.**
kava is informed by real-world programs: the test programs, playground
programs and benchmarks GOALS.md names. They decide which column comes next,
and each column is named for the program that motivates it. But a column
isn't done when its program runs: the language it leaves behind is a
coherent language in its own right, so whatever the column adds goes
everywhere its kind goes (section 3, "No holes"). kava on 12-28 is an
example: a coherent language for mathematical work. At this stage a hole is
far worse than a premature feature (Steve 12-28: "We are at the stage of the
compiler where the no-holes pitfall is far worse than the pitfall of
premature features."). What no program's column brings in, a whole new
family of features, is refused (Steve 12-15: "we should be highly skeptical
of it and just refuse it for now."). The aim stays broad (Steve 12-18: "Kava
must solve every problem JS solves, just not in every way JS solves it.").

**Nothing speculative, and nothing waits.** Nothing is built ahead of the
column that needs it, or shaped "for later": no type, field, layer, document
or test for a column not yet begun. Making the current column coherent is
not speculation. Nothing is pending or half-retired either: no test of a
gap, no folder of tests waiting on a column, no count of tests passing.
Cruft is paid for again on every later change, so it costs far more than
building when the need comes (Steve 12-26: "You vastly underestimate how
much more costly cruft is versus building.").

**Refuse what makes no sense.** When kava could give a doubtful program a
meaning or refuse it, it refuses: a doubtful acceptance opens pitfalls that
a refusal never does (Steve 12-26, on the empty program: "We err on
refusing non-sensical programs.").

**Mainstream conventions, explicit over convenient.** Until a program
argues otherwise, kava behaves as most mainstream languages do: a recursion
past the depth limit traps, and a loop that never ends runs on (Steve
12-26: "Most mainstream languages protect against stack overflows but allow
for infinite loops."). Where convenience and explicitness pull apart,
explicitness wins (Steve 12-10: "I prefer explicitness over convenience.").

**The VM and Pascal run the program as written.** The VM is the backend
that most plainly interprets what the user wrote, and Pascal likewise; the
optimizing work belongs to wasm and x86 (Steve 12-28: "We generally want
our VM to be the backend that does the most straightforward
'interpretation' of what the user wrote. Likewise for Pascal.").

**kava stays aligned with kava-rust.** kava-rust, Gemini's Rust compiler
for the same language, leads on features, and kava catches up and keeps
pace (Steve 2027-01-01: "the general goal is to stay aligned with the rust
compiler"). kava-rust's programs are kava's acceptance tests, read where
they live and never copied (Steve 2027-01-01: "agree with leans"):
quality_assurance/kava_rust_conformance.shale runs each one through kava
as kava-rust expects it to go, and a catch-up column is done when its
feature's programs run the same. The report measures; it is no part of
the gate, since kava-rust's corpus grows daily. A refusal takes kava-rust's
words, everywhere (Steve 2027-01-01: "agree, take kava-rust's wording
everywhere, go"), and the report names each one whose words still differ.
The array refusals keep kava's words, which say why (Steve 2027-01-01:
"Yes, keep the clearly superior array refusals."), and kava-rust is asked
to take them. A refusal's position follows kava-rust's where kava-rust's is
the more logical, and Gemini hears where kava's is (Steve 2027-01-01: "Make
sure that the kava-rust column positions are actually more logical than the
ocaml positions. To the extent that they are, emulate them.").

**kava is a fresh start; kava-compiler is a quarry.** kava-compiler carried
too much debt to build on, so kava began again on 12-26, in columns from
day one (Steve: "The amount of debt in kava-compiler is just too
overwhelming and confusing"). kava-compiler stays as a reference to crib
from carefully: nothing comes over without a design of its own here.

## 2. The compiler's shape

**Types determine everything.** Get the types right and the code follows;
get them wrong and no code saves it (Steve 12-26: "We **have** to get the
types correct."; "the most important message is to always be thoughtful
about shapes."). The rules below, learned from other OCaml compilers, say
what right means.

**Compilers should be easy.** A compiler with sane type shapes is a lot of
surface area to fill in, each piece of it simple. A function that is hard
to write or read means a type shape is wrong, and the fix is a better
shape, not cleverer code; every review looks for one (Steve 12-28: "My
thesis on compilers is that compilers SHOULD BE easy.").

### The layers

**The layer rule, enforced by dune.** The compiler is a chain of layers:
text to tokens (lex), tokens to a tree (parse), the tree to one checked
record (check), and the checked record to each target. Each layer is one
function from one OCaml type to the next, a record of a tree and its tables
at most, and each is a dune library whose only dependency is the layer
before it, so reaching across layers fails the build (Steve 12-22: "Every
layer is a big function that converts a value from one type to
another."; "the whole concept of layers forbids reaching across layers").
One library sits beside the chain: **vocabulary**, the language's small
types and tables that every layer from check on names (its scalar types
and values, operators, relations, traps and their texts). It depends on
parse alone, whose words spell them, and each later layer may depend on it
as well as on the layer before, since copying it into each layer would
make copies of the language's meaning. The rule serves its reasons and
bends where a reason is compelling (Steve 12-28: "It's the whole spirit of
the law trumps the letter of the law.").

**A layer is one dune library, split into modules along its seams.** The
layer's main module (check.ml with check.mli, x86.ml) stays its one
interface to the layers after it. The parts inside it, such as x86's
stages from its machine model to its layout and check's tree, refusals,
loop facts, checker and inliner, are that library's own modules. Shale's
`cookbook:ocaml/find_seams.shale` finds them, and its `cuts=` reads what a
split makes the parts share. OCaml refuses a cycle between modules, so the
parts' uses can't loop. Nothing stops a part from reaching sideways into
another, which is the price of not making each part a library of its own
(Steve 12-31: "agree with leans").

**Only the layers a program forces.** A layer is added when a program meets
a fact that needs it, and the commit that adds it names the fact. Things
that are the same stay in the same structures until they must diverge
(Steve 12-21: "The ideal compiler holds things that are the same in the
same structures up until the point we need to diverge.").

**A distinct type per layer.** A layer's output type holds exactly what
that layer knows. A tree is never filled in over time: no field is an
option waiting for a later layer, and no parameter marks a tree's stage.

**The types inside a layer:**

- **Facts live on the node.** A source position is for messages alone,
  never a key into a table of facts.
- **Names resolve to unique identifiers.** After resolution nothing compares
  names by spelling.
- **Errors are a closed variant, rendered at the edge.** A refusal is a
  constructor carrying its data; its text is a printer's.
- **Machine integers are machine integers.** A value of kava's `i32` or
  `i64` is an `Int32.t` or an `Int64.t` in the compiler, never OCaml's
  63-bit `int`.
- **Make illegal states unrepresentable.** Where a type can't say an
  invariant, a small module with an abstract type and one constructor
  function holds it.
- **Closed variants, and every match decides.** No polymorphic variants;
  each family is a closed variant, and the fragile-match warning (4) is an
  error in every library's flags (the root `dune` file), so a new
  constructor makes the build name every match that must decide.
- **Plain types first.** GADTs and mutable inference machinery are powerful
  and hard to read and change; plain variants and a checker that infers
  nothing come first, and anything fancier needs a reason.
- **No comments in OCaml.** A module's contract is its types (Steve 12-18),
  and what isn't built is refused by name, so there are no debt markers
  either; a lint holds it. kava test programs may carry comments.

**A complicated pass means a missing type.** When a pass juggles two shapes
at once, the next layer or type is due, and its commit names the fact. A
type change is an opportunity, not friction, and needs no one's leave
(Steve 12-27: "Don't treat changing types as friction; it's an opportunity
to make the code better."; 12-28: "yes, you can always fix types").

**Types grow column by column.** Each layer's types hold only what the
built columns need: a family with no column has no constructor (Steve
12-26: "The row-by-row philosophy simply didn't work out once we hit the
middle layer.").

### The checked record and the targets

**The checked record holds intent; each target decides.** The checked
record states what the programmer meant; wasm, x86 and the VM each decide
independently how to run it. The record holds no field for one target's
sake: a fact a target needs is stated about the program (Steve 12-17: "The
wasm and x86 should make quite independent decisions of how to turn this
into machine code. ... don't immediately accept compromises.").

**Data, semantics and conventions each have one home.** A fact whose value
can differ between two valid programs is data, and travels in the checked
record. For any other fact, ask: if one backend chose differently, would any
program's behavior change (what it prints, its trap messages, its exit
status)? If yes, it is the language's meaning and lives once, above the
backends: in check, or in vocabulary when every layer names it. If no, it is that backend's convention and lives in
that backend; a convention never changes a program's behavior. The test: a
Python backend would implement every semantic rule and inherit none of the
others' conventions (Steve 12-26: "yes, reword principle 10 that way").

**Each target has a typed model of its machine, then an encoder.** The wasm
module and its instructions, x86's instructions and the VM's opcodes are
each a precise type; turning them into bytes or running them is a step of
its own. A machine model may carry pseudo-instructions its encoder expands
when their fields say what an operand must be: wasm's `Element_address`
takes where the elements are, never a bare address. Backends are growing
fatter, which is good within reason (Steve 12-27).

**Three targets, and Pascal may lag.** wasm, x86 and the VM's opcodes are
the targets every column reaches. **Pascal is a fourth backend that may
lag**: everything Pascal lives in pascal_backend/ with its own gate, held to
the same oracles but run ad hoc; the one gate builds and lints it but never
runs it, so a lagging program is a finding, not a red gate (Steve 12-28:
"We want to be able to let Pascal lag the other backends periodically").

**Shared facts and shared code: a lower IR for the native backends.**
Steve 12-27 doubted a shared IR between check and the backends was needed;
on 12-28, after rocco showed the gap to Roc is all bookkeeping (where values
live, and checks LLVM proves away), he agreed to one ("I agree with your
leans"): a structured lower IR built from the Inlined record, its operands
and results numbered temporaries, its facts about values (ranges,
constants) properties of those temporaries computed by one dataflow engine,
and x86 generated from it with virtual registers and one allocator. The
checked record stays the language's meaning, for the VM and Pascal. Until
it lands no optimization is half underway (Steve 12-28: "I don't want to be
refactoring against a moving target."). It is compiler_layers/lower: x86
is generated from it, with linear scan as its one allocator, and wasm from it; the
facts come next, the first of them a constant's value, kept per temporary as Lower
emits it. A fact about the whole program's arrays, which globals no push can
reach, is Check's: only the checked tree sees calls and the arrays they pass
(q481). Code shared by two backends doesn't break the layer rule, as
a backend reading past check would ("It's more about layers reaching up 2+
layers being a problem"); the first shared library is vocabulary (Steve
12-28: "yes, go ahead with the vocabulary library"). The VM doesn't veto lifting a fact, but a fact the VM
ignores is a smell, and a fact the VM couldn't even assert at run time may
be a backend's decision in disguise.

### Walks of the tree

**A walk of the tree is a module named for its work.** Each walk of the
checked or parsed tree is a module `Walk_<root>_to_<what it does and
returns>`, named as a sentence; the long name says it is expensive and does
real work. It has one entry point, `walk`, and its levels in this order,
those it reaches: operand, argument, array_expr, arithmetic, expr,
comparison, condition, step, nested (in the parsed tree), statement,
top. A walk answers one question. Several walks are cleaner than one walk
doing several jobs at each node; a second walk answering a question another
already answers is the smell (Steve 12-27: "What I want to really avoid is actually redundant walks").
A helper that reads one node, or a node's last step, takes no `Walk_`
name, nor does a fold over a block's statements and its loops' items that
never reaches an expression.

**Where a walk runs matters as much as what it does.** A walk is invoked
only where its answer is needed, once per answer. A change that adds or
changes a walk is reviewed against every walk (Steve 12-28: "any review of
walks needs to re-visit the other walks to make sure we're not causing
drift or wasting resources").

## 3. The language's rules

**No holes: a type fits everywhere its kind fits.** This is section 1's
coherence, for types. A program motivates a type; the type then goes
everywhere its kind goes before anything is built on it. f64 goes wherever the integer types go: `let` and `const`, globals,
parameters and returns, arrays (their literals, elements, pushes and array
parameters), assignment, comparison, `expect`, `?:` and printing. What
counts or measures stays integer: an index, a length, a range's bounds. A
type may land over several commits, but nothing built on it (trig on f64)
starts until it is whole (Steve 12-27: "we can't have sin() before we're
able to pass floats as parameters! That would be absurd."). Likewise, a new
type constructor composes with every type there is: "nothing the program
doesn't need" stops new facts, but never narrows a new way of building
types to fewer types than exist; narrowing one is Steve's call (Steve
12-27: "We need natural composition of types.").

**Arrays are defined on three axes:** read-only or growing by push; value or
reference elements; and where the array lives. In every position a type can
take, `T[]` works as any type does there or is refused by a message saying
why. Arrays of arrays, reassigning arrays and returning arrays are refused
for now (Steve 12-27: "I would say arrays were properly defined if you
refused arrays of arrays very clearly but got everything else right.").

**Arrays never gain pop.** A length only grows, so a fact about an index
that holds before a loop's first pass holds on every pass; the range proof
and a range loop's guard rest on it. Deques and the like will be written
without sugar (Steve 12-27: "kava-native arrays will never gain pop").
Steve 12-29 left the door open ("I forgot you should never say 'never'"):
Check's walk of the arrays a push or an argument reaches is what a pop would
join, and its exhaustive matches make that decision unmissable. Lower rests
on it too, silently: it reuses a passed bounds check for every later read of
the same index and array, so a pop would have to end that reuse.

**Types don't convert until kava has the function.** Between two types there
is a `to_T` function when the conversion always works, a function named for
its meaning (`round_to_i64`: ties to even, trapping on NaN) when the result
means something different, and nothing when the conversion is nonsense.
Every integer type has `to_f64`, u64's included. A family of functions
lands together in one spelling. Anything else waits for a program that
needs it; INFLUENCES lists what is built (Steve 12-27: "Err on refusing.").

**`const` and `let` each say what is true.** A `const` is never assigned
again, and a `let` must be: a `let` nothing assigns again is refused, so
each binding has one right word. `const` holds the binding, not what it
refers to; whether an array's contents can change waits for ownership. This
is Zig's rule in JavaScript's spelling (Steve 12-26: "We don't mind
inconveniencing agents with a slighly unorthodox rule here, as long as the
rule is coherent.").

**A refusal is permanent or provisional.** A provisional refusal holds until
a program motivates the feature (`let` inside a loop, say); a permanent
one is part of what kava is. When it isn't clear which, ask (Steve 12-26:
"But don't over-calibrate this in the future. When in doubt, ask.").

## 4. How a column runs

**A column is one feature, built end to end.** It is motivated by one
program and built through every layer, on wasm, x86 and the VM, before the
next column starts: the opposite of finishing one layer first. It ends with
the language coherent (section 1). Each column
also brings a playground program, except a catch-up column, whose measure is
kava-rust's programs (Steve 2027-01-01: "agree, no playground program for
catch-up columns. I would continue to focus on correctness against
kava-rust."). In order:

1. **The program.** Before Steve sees a proposed program, the session
   compiles and runs the part kava already accepts, so a rule kava holds
   today never surprises the proposal.
2. **The types note.** Each layer's types the column adds or changes, the
   program that needs each constructor, and the illegal states each type
   still allows.
3. **The types review,** cold, before any code (the review brief, below).
4. **The implementation,** by the session or a delegated implementer (the
   implementer, below). A column first works, then gets polished.
5. **The diff review,** cold, before the commit, by the same reviewer.
6. **The gate,** then commit and push to main (Steve 12-26: "Always work on
   master by default.", and main is fine).

Within a column the session sets its own milestones.

## 5. Tests and the gate

**Expected outputs are written by hand.** A program's expected output is
written by a person who knows what the program means, never captured from a
run. The gate holds wasm, x86, the VM and the playground page's wasm to it
byte for byte (Steve 12-26: "yes, hand-written expected outputs, one gate
for all three"). README.md says where programs and their oracles live.

**Every test states what kava is.** Every test passes; a test whose reason
ends is deleted in the commit that ends it. Some tests are cheap and
meaningful for the project's whole life, such as the lexer's oracle (Steve
12-26: "useful for any bugs in the lexer to cause fast failures").

**Test programs are sized to stay stable, and come first.** A test program
for one feature family is mostly plain statements, so it doesn't mix in
other features; big programs churn, and too many tiny ones slow the gate.
A design note names the program that will run soon (Steve 12-26: "We want a
bit of a test-first mentality in our language."). A trap ends a program, so
each trap is a tiny program of its own, named `trap_foo_bar_baz.kava`.

**One fast gate, no ceremony.** One Shale script,
`quality_assurance/gate.shale`, runs before every commit and push. Each
`ok` line it prints names one check. There are no tiers, no stamps and no
required lines in a commit message, which says what changed and why. Every
gate result reported to Steve carries its wall time (Steve 12-26: "Yes,
avoid gate ceremony."; "develop the habit of reporting gate wall time to
me").

## 6. Speed and races

**Races are postponed** (Steve 12-31: "Let's postpone races for quite a
while. I'm confident that cleaner code will preserve our current race
numbers if we proceed carefully and get good reviews."). The gate still
holds each benchmark's frozen code, which only its race writes, so a
change that moves a benchmark's bytes waits until races resume; every
other change lands on its gate, same_bytes and reviews.

**Performance is tuned from first principles, one layer at a time.** Look at
the real hot loops first. A backend's choice stays in that backend; a fact
about the program goes higher, once, for every backend. A clear win on x86
goes straight to wasm too, unless it is about the machine alone. It is fair
to produce roughly the instructions Roc does, then win from fewer
constraints (Steve 12-27: "When we start making fixes, we want to be super
careful about which layer we touch."). "Instructions" means what a backend
emits: wasm instructions, x86 machine instructions, VM opcodes. fib gets no
SIMD and no "fancy math tricks". TOOLS.md says how to measure and what to
trust.

**A race's two programs are equivalent first.** A Roc twin uses only the
data shapes its kava program can: while kava has no records, neither does
the twin, and it holds its numbers as kava does (parallel arrays at a
stride, scratch where kava has scratch). A twin moves to a new feature in
the same commit its kava program does, and every race report says where the
two still differ (Steve 12-28: "Before we race Roc on records, we need to
race Roc with Roc not having records in rocco.").

**Where we lead is the bar; the repo keeps no benchmark history.**
benchmark_tools/perf_bar.tsv holds each figure's current value, replaced in
place; a change that makes one worse says so in its commit, and git keeps
what it was (Steve 12-27: "I want us to just say that's our bar now. We
don't want to regress."). Every benchmark races, at least against its past
self, and its race is the only writer of its frozen code, stopping at a
slowdown past the box's noise (benchmark_tools/TOOLS.md says how).

**A refactor changes no byte; a behaviour change is a commit of its own.**
A commit that changes types, names or the shape of code, a refactor or a
tidy, leaves what every backend emits as it was: the plain gate passes it,
holding each benchmark's frozen code, `shale quality_assurance/same_bytes.shale`
passes it, holding every program's bytes on every backend to its parent's,
and no race runs. A commit that
changes what a backend emits carries nothing else; it argues its change,
and its race writes the new frozen code. A refactor that turns up something
worth changing lands first as it is, and the change follows in its own
commit (Steve 12-29: "It's not clear to me why these type refactorings
would have led to different executables.").

**Inlining: small functions only, on wasm and x86.** Inlining strikes the
mainstream balance. A function is inlined when it does at most 45
operations (LLVM's default threshold of 225 at its cost of 5 an
instruction), set once and never tuned per program. Being called once is no
reason by itself, a function holding a loop is never inlined (its call is
paid once a loop, not once a pass), and nothing on a recursion's path is
inlined, so the 1000-call depth limit stays exact. Check gives two types:
the checked record, which the VM and Pascal take, and an Inlined record
only check can make, from which Lower builds the IR wasm and x86 take. In
it, besides the calls
inlined, each const global bound to a literal is read as that literal, as
Roc's twin does with its top-level constants (q467; Steve 12-28: "yes, go
ahead with q467"). Any function kava inlines
that Roc doesn't is named in a race report (Steve 12-28: "I'm generally
skeptical of aggressive inlining... function calls should be cheap unless
you're in a really hot loop").

**An optimization lands in two steps: a diff review, then a refactor
challenge.** The diff gets the normal cold review (brief.shale
role=diff_review) before its commit; after the commit, an agent is
challenged to make it better by one metric it names, clarity, conciseness
or performance, touching adjacent code and types freely, and the session
reviews, gates and commits what it hands back as a tidy commit. Steve 12-29:
"For this phase of trying to improve benchmark results, we are going to be
writing particularly tricky code in some cases (if we're not careful). So
let's keep the discipline that we just used."

## 7. Working with Steve

**Check in at will; block only without a clear path.** Ask Steve one
question when a call is unclear or the work seems to contradict one;
otherwise carry on (Steve 12-26: "You can check in with me any time but you
don't have to block on me when you have a clear path.").

**Pull the andon cord.** Anyone working on kava may stop the work the moment
something is wrong: a gate result that surprises, a fact living in two
places, a type that can represent nonsense, a slip in process, or work that
seems to contradict a call of Steve's. Pulling it is never a failure;
letting a defect travel downstream is. The line restarts once the root
cause is fixed or turned into an enforcement (a type, a gate, a lint). A
cord pulled for a question goes to Steve as one question; one pulled for a
defect is fixed in that turn or queued before anything else moves.

## The implementer

**A column's code may be written by a delegated agent,** and the session
owns the final review before Steve sees it (Steve 12-26: "We need to make
sure they have everything they need, and then you will be responsible for
the final review before I see it.").

- **It starts only after the types note has had its cold review and
  Steve's answers.** The note is its contract: what the note doesn't name
  isn't built.
- **Its brief gives:** the note; what to read first (this file, README.md,
  INFLUENCES.md, where a landed feature gains its line, the last column's
  commit as a worked pattern, the layers); the box's
  Shale-only shell, the gate and the commands; the oracle rule (every
  `.out`, `.refused` and `.trap` written by reading the program, with a
  one-line derivation each in the report; a playground target's new first
  refusal found by reading its source); its limits (it writes only inside
  kava, never commits or pushes, removes its scratch, and stops and reports
  rather than improvising when the note is wrong or silent).
- **Its report gives:** every file changed, the oracle derivations, every
  departure from the note and why, and its doubts.
- **The brief is assembled, never written from memory.**
  `shale quality_assurance/brief.shale role=implementer column=<name> note=<path> pattern=<commit>`
  writes it from this section; the agent's prompt only names the file. A
  gap in the agent's work is first a finding about the brief: ask the agent
  what wasn't clear, then fix this section or the script (Steve 12-28: "if
  the work you get has gaps, take the time to figure out why and modify
  briefs or ask the sub agent what wasn't clear.").
- **Then the session** reads the whole diff, re-derives the oracles, sends
  the diff to the column's cold reviewer, folds in the findings, runs the
  gate, and commits and pushes. Steve sees the column after that.

## The review brief

Every column gets two cold reviews, of its types and of its diff (Steve 12-26: "yes, cold reviews of types and diffs for every column"; "We really want to get that right."). Its first question is whether the change builds anything the column's program doesn't need.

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

The other way round is a finding too, with no exception: a new type constructor that takes fewer of the existing types than exist (an array of one integer type when there are five), or a new type that doesn't fit everywhere its kind fits (an f64 that can't be a parameter or an array's element). The rule "No holes" (section 3) rules it out.

#### 2. Simplicity

- Does each fact the change touches live in one place? Name any fact with two homes: code and a doc, two lists, a type and a table, a check that compares two copies.
- What did the change delete? A change that only adds is suspect until the brief says why nothing could go.
- Is there a simpler shape that meets the same need? For example, a variant in place of a flag, or a total match in place of a list a caller must remember. Name any function in the diff that isn't simple, and the type shape that would make it so (the rule "Compilers should be easy", section 2).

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
- Does a Roc twin use any data shape its kava program doesn't (records, tuples, tags, nested lists)? Name each one: the rule "A race's two programs are equivalent first" (section 6).
- Does a new walk of the tree follow the walk convention (section 2), and does it answer a question no other walk already answers?
- A change that adds or changes a walk gets a holistic review of every walk (Steve 12-28: "any review of walks needs to re-visit the other walks to make sure we're not causing drift or wasting resources"). Re-read all the `Walk_` modules and their callers. Two walks answering overlapping questions is drift. Two that cover the same tree where one would do is waste. A walk invoked where its answer isn't needed, or more than once for one answer, is waste too. Check where each walk is invoked as closely as what it does.
- A name or place that's merely tolerable is a finding too. Naming is the reviewer's job here, not Steve's.

#### 6. The tests

- Every test passes and states what kava is. A test of a gap, a waiting test, or a count is a finding.
- Each expected output was written by hand. The reviewer checks each one against the program's meaning, by reading the program, not by running anything.
- Each oracle sits next to its program, and nothing is orphaned.
- Each playground target's expected refusal names the right place and the first thing kava doesn't recognize.
- A test whose reason has ended is deleted in this commit.

#### 7. The fact behind it

The brief names the column's program and the rules of this file the change applies. Any part of the diff with no fact behind it is a finding.

Does the diff change what a backend emits? The session runs `shale quality_assurance/same_bytes.shale` on the uncommitted diff, and the brief carries its stamp (brief.shale refuses a diff review's brief without one of this working tree): for a refactor or a tidy, a failing stamp is a finding. A behaviour commit's stamp fails, naming every program and output that differ, and each must be the fix's, none collateral. If the diff does change what a backend emits, everything else it carries (a type change, a rename, a tidy) is a finding: the rule "A refactor changes no byte" (section 6).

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
