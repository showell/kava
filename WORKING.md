# Working on kava

How kava is built: Steve's standing calls and the order of work. This file
grows as Steve decides; nothing is written here ahead of a decision.

## Steve's standing calls

- **A fresh start, built in columns from day one** (12-26). kava-compiler
  carried too much debt to keep building on ("The amount of debt in
  kava-compiler is just too overwhelming and confusing"), so kava starts
  again here. kava-compiler stays as a reference to crib from carefully
  and with discipline; nothing comes over without a design of its own.
- **A column runs end to end on all three targets.** The targets are wasm,
  x86 and the VM's opcodes; the language of the compiler is OCaml. The
  first column's program is `let i = 1; let j = 10 + i; print_line(j)`.
- **Types grow column by column** (12-26: "Yes, we need to grow column by
  column. The row-by-row philosophy simply didn't work out once we hit the
  middle layer."). Each layer's types hold only what the built columns
  need: a family with no column has no constructor.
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
  forces"). Steve, 12-21: "The ideal compiler holds things that are the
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
- **Explicit over convenient** (12-26: "yes"). Steve, 12-10: "I prefer
  explicitness over convenience." No polymorphic variants; each family is
  a closed variant; the fragile-match warning (4) is an error in every
  library's flags, so a new constructor in a later column makes the build
  name every match that must decide.
- **Programs drive the columns** (12-26: "yes, programs drive the
  columns"). Steve, 12-15: "If none of our benchmark programs or
  playground programs or soccer/campfire/queens examples motivate the need
  for a JS feature, we should be highly skeptical of it and just refuse it
  for now." And 12-18: "Kava must solve every problem JS solves, just not
  in every way JS solves it." Each column is named for the program that
  motivates it and builds only what that program needs; fib's needs set
  the order after the first column. GOALS.md holds the programs.
- **Programs live under kava_programs/, flat, each beside its oracles**
  (12-26: "yes, start flat for sure. Certainly the playground should stay
  flat."). `kava_programs/corpus/` holds the test programs and
  `kava_programs/playground/` the playground's; a program's oracles sit
  beside it (`j_eleven.kava`, its hand-written `j_eleven.out`, its
  `j_eleven.tokens`), so they move and go together, and a gate finds a
  program without its oracle or an oracle without its program.
- **Every column gets two cold reviews** (12-26: "yes, cold reviews of
  types and diffs for every column"): one of its types before any code, one
  of its diff before the commit. The reviewer is a read-only agent; the
  writing, the gates and the commits stay with the session. Its first
  question is whether the change builds anything the column's program
  doesn't need. The brief is being drafted with Steve.
- **Nothing premature, careless or speculative** (12-26: "We can't do any
  work prematurely, carelessly, or speculatively."). Documents and test
  programs are added when a column needs them.
- **The directory organization is thoughtful** (12-26): each folder is
  decided when something first needs it.
