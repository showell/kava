# kava

A small research language with JavaScript's syntax, compiled by OCaml to three
targets: x86-64 executables, wasm, and kava's own VM.

- `compiler_layers/`: the compiler, one dune library per layer: lex, parse,
  check, then the vm, wasm and x86 backends.
- `command_line_tools/`: `kava`, the compiler's command, and `kava_vm`, the
  VM's runner.
- `kava_programs/`: every kava program, each beside its expected outcome:
  `test_programs/`, `playground/` (what the playground page offers) and
  `playground_targets/` (playground programs that don't run yet).
- `quality_assurance/`: `gate.shale`, the one gate every commit passes:
  `shale quality_assurance/gate.shale`.
- `WORKING.md`: how kava is built, and the decisions it is built on.
- `GOALS.md`: the kava programs we want to run.
