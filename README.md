# kava

A small research language with JavaScript's syntax, compiled by OCaml to three
targets: x86-64 executables, wasm, and kava's own VM, with Pascal a fourth
(`pascal_backend/`).

- `compiler_layers/`: the compiler, one dune library per layer: lex, parse,
  check, then the vm backend, and `lower/`, a structured IR built from
  check's inlined record, which the wasm and x86 backends take; beside them,
  `vocabulary/`, the
  language's small types and tables (scalars, values, operators, traps and
  their texts) that check and every later layer name.
- `compiler_driver/`: what the commands and the playground share: the
  lex-parse-check chain, a VM outcome's text and exit status, and the
  statuses of a refusal, an undecodable program and a misused command.
- `command_line_tools/`: `kava`, the compiler's command, and `kava_vm`, the
  VM's runner (`kava_vm opcodes FILE...` lists the opcodes VM code holds).
- `pascal_backend/`: the fourth backend, which may lag the other three: the
  layer `pascal/` (the checked record to a Pascal program), the command
  `kava_pascal/` (`kava_pascal SOURCE OUT.pas`), `kava_runtime.pas` (the
  runtime unit every program uses) and `gate.shale`, its own gate, run on a
  more ad hoc basis than the one gate: `shale pascal_backend/gate.shale`.
- `kava_programs/`: every kava program, flat in one of four folders:
  `test_programs/` (what kava is: each program states a rule it holds),
  `playground/` (what the playground page offers), `playground_targets/`
  (playground programs that don't run yet) and `benchmarks/` (programs we
  race or measure). Each program sits beside its hand-written oracles,
  sharing its name: exactly one of a `.out` (what it prints) and a
  `.refused` (the compiler's refusal), plus a `.trap` (how it ends) when it
  traps and a `.tokens` (the lexer's output) when the lexer is under test. A
  benchmark also sits beside its frozen code, `.wasm.code` (its wasm module
  as text) and `.x86.code` (its executable disassembled), which the gate
  holds the compiler's output to, and its Roc twin, a `.roc` of the same
  name, when it races Roc. The gate refuses any other file there.
- `kava_library/`: kava's library, kava source compiled with each program
  that names it, and only what that program reaches.
- `browser_based_playground/`: the playground page, which compiles the edited
  program in the browser and runs it on the VM, and shows its Pascal
  translation in a dialog: `playground.ml` (the layers linked for the page,
  built to wasm by wasm_of_ocaml), `index.html`, `playground.js`,
  `run_under_node.mjs` (the page's wasm under node, for the gate) and
  `build.shale` (the page's assembly). The gate holds the page's wasm to every program's oracles
  under node, and the VM code and Pascal it compiles to kava vm's and
  kava_pascal's byte for byte, and assembles the page in
  `_build/playground_site/`. Each
  program in `kava_programs/playground/` starts with a `// <title>` line.
- Building needs the opam switch the gate names (dune 3.17 or later,
  wasm_of_ocaml, js_of_ocaml, binaryen), wasmtime and node; the gate's
  frozen benchmark code also needs objdump, readelf and sha256sum.
- `quality_assurance/`: `gate.shale`, the one gate every commit passes:
  `shale quality_assurance/gate.shale`. Each `ok` line it prints names one
  thing it holds. `programs.shale` is what it shares with Pascal's gate: the
  build, which programs there are and what each is held to.
  `cases_exercised.shale`, which the gate runs, holds that every refusal,
  trap, builtin and VM opcode is exercised by some program, and every
  Lower operation and statement by some test program, and
  `ocaml_values_used.shale`, which it runs too, that every OCaml value is
  used. And
  `brief.shale`, which assembles a delegated agent's brief: a column's
  implementer or reviews from WORKING.md's sections, or a task from its file. And `differential_programs.shale`, run by
  hand, never by the gate: it generates well-typed programs from a seed and
  holds the VM, wasm and x86 to each other on every one. And
  `mutations_killed.shale`, run by hand too: it makes each of its one-edit
  mutations of the compiler in turn, runs the gates on it, puts the file back
  byte for byte, and names each mutation no gate fails. Its mutations are
  `mutations.shale`'s, whose anchors the gate holds to one match each. And
  `same_bytes.shale`, run by hand before a commit meant to change no output:
  it builds a base commit's compilers (HEAD's by default) and holds every
  program's bytes on every backend, refusals included, to theirs, leaving a
  stamp of the tree it held (`same_bytes_stamp.shale`) that a diff review's
  brief (`brief.shale`) carries and refuses without. And `x86_diff.shale`,
  which shows how two x86 executables' code differs, addresses and padding
  aside: one program's base and now after a failing same_bytes, a
  benchmark's frozen code against the last gate's build, or any two. And
  `kava_rust_conformance.shale`, run by hand after the gate: kava-rust's
  programs, read where they live, each held to what kava-rust expects of it,
  with the features kava still lacks grouped by refusal.
- `WORKING.md`: how kava is built, and the decisions it is built on.
- `GOALS.md`: the kava programs we want to run.
- `INFLUENCES.md`: the languages each built feature comes from.
- `benchmark_tools/`: the tools that race and measure the benchmarks: the
  fib race and the rocco race, each kava against its Roc twin
  (`shale benchmark_tools/run_fib_race.shale`, `shale benchmark_tools/run_rocco_race.shale`,
  each header has the rules), and what each other tool answers, in
  `benchmark_tools/TOOLS.md`.
- `scripts/deploy.shale`: the playground page to
  https://kava.lynrummy.com/playground/, with `ops/kava.lynrummy.com.caddy`,
  its site block on the prod droplet (the script's header has its steps).
- `ideas/`: brainstorms a queue item will revisit; nothing in them is decided
  except where Steve's replies say so.
