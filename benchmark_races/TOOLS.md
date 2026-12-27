# The fib race's tools

What each tool answers, and how to run it, from the repository's root.
Steve 12-27: "I would mostly distrust wall time for any real precision on
this box." So the numbers to trust are exact counts; wall time is a sanity check.
And: "With the exception of dedicated machines (not quite ready for that yet),
I want us to do whatever we can to have a good feel for performance. Even with
all the caveats."

## The box, as of 12-27

- A DigitalOcean droplet: a KVM guest on 2 vCPUs. `lscpu` gives family 6,
  model 85, stepping 7, which is Cascade Lake.
- **No hardware counters, and root wouldn't help.** `perf_event_paranoid` is 4,
  but beyond that the guest has no CPU performance-monitoring unit:
  `/sys/bus/event_source/devices` lists no `cpu`, and the CPU flags have no
  `arch_perfmon`. perf would see only software events.
- **Code layout alone can move a time by several percent.** Cascade Lake has
  Intel's JCC erratum fix: a jump that crosses or ends on a 32-byte boundary
  isn't served from the decoded-instruction cache. So a change that only
  moves the code can make it faster or slower, and Cranelift's layout isn't
  ours to choose.
- **wasm's real target is the browser** (Steve 12-27). V8 and SpiderMonkey
  compile it, not Cranelift. wasmtime here is a proxy: worth measuring,
  never the final word. node is V8, so it is the nearer proxy.
- **V8 has no on-stack replacement for wasm** (kava-compiler's docs/RACES.md).
  Under node's defaults a function starts in Liftoff, V8's baseline compiler,
  and TurboFan's code is used only from its next call, so a hot loop in a
  function called once stays in Liftoff. `--no-liftoff` compiles every
  function with TurboFan first: the two compilers' code at its best, the flag
  that gave Roc a fair race there. The defaults are what a user runs. On
  12-27 at F(300000) the two were within 3% for kava-wasm, as addInto is
  called on every step; an A/A run under `--no-liftoff` gave 0.993.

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
  start, which varies a little run to run (about 0.05% at F(5000)), and its
  code lands at a new address each run, so read its hot loop's figures, which
  repeat exactly, not its total.
- **`loop_cycles.shale`**, what the hot loop costs a pass on this CPU, by
  uiCA's model: `shale benchmark_races/loop_cycles.shale who=kava-x86|kava-wasm|roc`.
  It lays the hot loop out as one straight block, as a pass runs it (each
  taken jump followed, a check's jump inverted to fall through), then prints
  uiCA's throughput and bottlenecks and its cycles a pass at the alignments
  0, 4, ..., 60. The block leaves the taken jumps out, and uiCA can't see what
  they cost, so it prints how many there are: the model flatters code with
  many, as Cranelift's has.
- **`hot_code.shale`**, the library both use: the counting under callgrind.
- **The performance log**, `perf_log.tsv`: every figure the tools above
  measure, one line each, with the commit and whether the tree had changes
  (`perf_record.shale` writes it; `ab_time.shale` logs only with `label=`).
  Read it with `shale benchmark_races/perf_trend.shale who=kava-x86` (or
  `tool=`, or nothing for every series). Commit the log with the change it
  measured, or after; a line from a changed tree measured code no commit holds.
- **`ab_time.shale`**, whether a change made a build faster: two builds of one
  contestant, `a=` and `b=` (a .wasm runs under wasmtime), alternating on
  CPU 1, each side's median and the median of b over a. Calibrate the box's
  noise with an A/A run, the same build on both sides: on 12-27 one gave
  1.006, single rounds within about 6%. Steve 12-27: race each backend
  against its past self between the first and the final race, not against
  Roc.
- **`fib_contestants.shale`**, the library both use: the gate first, then the
  contestants built for an N.
- **`verify_fibonacci.js`**, the oracle: F(N) by node's BigInt.
- **`wasm_under_node.mjs`**, the V8 host: a kava .wasm run by node's WASI.
  `fib_contestants.shale` races kava-wasm under it twice, as `kava-wasm-v8`
  (`--no-liftoff`) and `kava-wasm-v8-defaults`, and `ab_time.shale host=v8`
  (or `v8-defaults`) A/Bs under it. hot_loop.shale can't list V8's code,
  which exists only while it runs.

## Third party

- **valgrind's callgrind** (`--dump-instr=yes --branch-sim=yes`): exact
  instruction and branch counts, the same every run. Its mispredicts come
  from a model of a predictor, not this CPU's, so they rank branches but
  don't price them.
- **objdump** (`-M intel`): kava's executable has no sections, so it is read
  as raw bytes at its load address, which `readelf -l` gives
  (`-b binary -m i386:x86-64 --adjust-vma=`).
- **wasmtime compile** (`-o x.cwasm`) writes Cranelift's machine code as an
  ELF with one symbol for each wasm function. `wasmtime run --allow-precompiled`
  runs it, under valgrind too.
- **uiCA** (Andreas Abel's model of Intel cores, at `build:uica/uiCA`, set up 12-27
  with its `setup.sh` once python3.12-dev was installed) predicts a loop's
  cycles per pass on Cascade Lake (`-arch CLX`). It reports the bottleneck
  (ports, decoder, the decoded-instruction cache, dependencies) and flags
  blocks the JCC erratum keeps out of that cache. It models one straight
  block; `loop_cycles.shale` lays the loop out as one. The sweep over
  alignments matters more than any one number; what it showed for a loop
  belongs in the commit that changed that loop.
