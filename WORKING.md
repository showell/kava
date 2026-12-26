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
- **Nothing premature, careless or speculative** (12-26: "We can't do any
  work prematurely, carelessly, or speculatively."). Documents and test
  programs are added when a column needs them.
- **The directory organization is thoughtful** (12-26): each folder is
  decided when something first needs it.
