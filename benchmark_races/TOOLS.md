# The fib race's tools

What each tool answers, and how to run it, from the repository's root.
Steve 12-27: "I would mostly distrust wall time for any real precision on
this box." So the numbers to trust are exact counts; wall time is a sanity check.

## Ours (Shale)

- **`run_fib_race.shale`**, which is faster: each contestant's wall and CPU
  time on CPU 1 under the timing lock, and its F(N) held to node BigInt's.
  Run it as `shale benchmark_races/run_fib_race.shale n=20000`; with no `n` it
  runs the full size, 740000.
- **`hot_loop.shale`**, where the instructions go: a contestant under
  callgrind, its totals, its instructions a pass of the hot loop, and the hot
  code disassembled with each instruction's count and simulated
  mispredicts. Run it as `shale benchmark_races/hot_loop.shale who=kava-x86|kava-wasm|roc n=5000`.
  kava-wasm runs from Cranelift's code compiled ahead, so the counted code
  is the code it prints, by wasm function. Its totals include wasmtime's own
  start, so read its hot loop's share, not its total.
- **`fib_contestants.shale`**, the library both use: the gate first, then the
  contestants built for an N.
- **`verify_fibonacci.js`**, the oracle: F(N) by node's BigInt.

## Third party

- **valgrind's callgrind** (`--dump-instr=yes --branch-sim=yes`): exact
  instruction and branch counts, the same every run. Its mispredicts come
  from a model of a predictor, not this CPU's, so they rank branches but
  don't price them.
- **objdump** (`-M intel`): kava's executable has no sections, so it is read
  as raw bytes (`-b binary -m i386:x86-64 --adjust-vma=0x400000`).
- **wasmtime compile** (`-o x.cwasm`) writes Cranelift's machine code as an
  ELF with one symbol for each wasm function. `wasmtime run --allow-precompiled`
  runs it, under valgrind too.
- **perf** is unusable: `perf_event_paranoid` is 4 on this box, so there are
  no hardware counters.
