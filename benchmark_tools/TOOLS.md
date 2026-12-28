# The benchmark tools

What each tool answers, and how to run it, from the repository's root. The
programs they race and measure are in `kava_programs/benchmarks/`, each at the
size the gate runs it, beside its oracles, its frozen code and its Roc twin
when it has one; each tool sets the size it times.
Steve 12-27: "I would mostly distrust wall time for any real precision on
this box." So the numbers to trust are exact counts; wall time is a sanity check.
And: "With the exception of dedicated machines (not quite ready for that yet),
I want us to do whatever we can to have a good feel for performance. Even with
all the caveats."

## The box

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
  that gave Roc a fair race there. The defaults are what a user runs.
- **node's WASI can crash with a large wasm memory** (q399). Called as a V8
  "fast API call", WASI's `fd_write` allocates; with a large wasm memory that
  reports external memory pressure, which starts a garbage collection inside
  the fast call, and the collector's walk of the TurboFan frame segfaults
  (gdb: `InnerPointerToCodeCache::GetCacheEntry` under
  `ReportExternalMemoryPressure` under `uvwasi_fd_write`). It struck about 3%
  of runs of a program holding two million-element arrays: 6 of 200, and 0 of
  200 with `--no-turbo-fast-api-calls`, which both V8 hosts pass. A
  browser has its own WASI, so this is node's alone.

## Ours (Shale)

- **`run_fib_race.shale`**, which is faster: each contestant's wall and CPU
  time on CPU 1 under the timing lock, and its F(N) held to node BigInt's.
  Run it as `shale benchmark_tools/run_fib_race.shale n=20000`; with no `n` it
  runs the full size, 740000. It prints each contestant's median.
- **`run_rocco_race.shale`**, the same for the rocco race, one frame of
  Rocco's 3D game math in f64 run ROUNDS times, its checksum held to the known
  one at the full size and, below it, to Roc's own, from an untimed run of
  Roc's contestant. Run it as
  `shale benchmark_tools/run_rocco_race.shale rounds=3000`; with no `rounds` it
  runs the full size, 60000.
- **`hot_loop.shale`**, where the instructions go: a contestant under
  callgrind, its totals, its instructions a pass of the hot loop, and the hot
  code disassembled with each instruction's count and simulated
  mispredicts. Run it as `shale benchmark_tools/hot_loop.shale who=kava-x86|kava-wasm|kava-wasm-v8|roc n=5000`;
  `program=rocco` counts the rocco race's contestant instead, n its rounds.
  kava-wasm runs from Cranelift's code compiled ahead, so the counted code
  is the code it prints, by wasm function. Its totals include wasmtime's own
  start, which varies a little run to run (about 0.05% at F(5000)), and its
  code lands at a new address each run, so read its hot loop's figures, which
  repeat exactly, not its total.
- **V8's code, in the same tools.** kava-wasm-v8's code is listed as
  Cranelift's is, named `wasm-function[i]` with its compiler; hot_code.shale's
  header says how it is read from V8's own listing. Three things differ from
  wasmtime:
  - **node's own start runs more often than the race at F(5000),** so the hot
    code is taken from the code V8 listed alone. The totals are the whole
    run's, and the hot loop is a small share of them (6% at F(5000)).
  - **Under valgrind, V8's tier-up comes late.** valgrind runs one thread at a
    time, so TurboFan's background compile of a function lands late in a
    short run, and kava-wasm-v8-defaults' hot loop is Liftoff's code, though
    a real run reaches TurboFan: timed, the defaults match `--no-liftoff`.
    So the tools refuse to count the defaults (Steve 12-27: "yes, drop
    both"); they are timed, never counted.
  - **TurboFan's loop checks the stack on every pass** (`cmp rsp,[r13-0x60]`),
    V8's interrupt check, which Cranelift's code has no counterpart for.
- **`loop_cycles.shale`**, what the hot loop costs a pass on this CPU, by
  uiCA's model: `shale benchmark_tools/loop_cycles.shale who=kava-x86|kava-wasm|kava-wasm-v8|roc`.
  It lays the hot loop out as one straight block, as a pass runs it (each
  taken jump followed, a check's jump inverted to fall through), then prints
  uiCA's throughput and bottlenecks and its cycles a pass at the alignments
  0, 4, ..., 60. The block leaves the taken jumps out, and uiCA can't see what
  they cost, so it prints how many there are: the model flatters code with
  many, as Cranelift's has.
- **`routine_costs.shale`**, where all of a contestant's own instructions go,
  by routine and by kind of work (calls, checks, loads and stores, f64
  arithmetic, moves, ...): `shale benchmark_tools/routine_costs.shale who=kava-x86|kava-wasm|roc n=3000`
  for rocco (the default), `program=fib` for fib, `show=<part of a routine's name>`
  to list those routines with each instruction's count and kind. Its header
  gives each kind's rule. kava's x86 has no symbols, so its routines are
  named by their address in the image.
- **`roc_inlined.shale`**, which of a race's functions each compiler keeps
  as calls: `shale benchmark_tools/roc_inlined.shale` for rocco (the
  default), `program=fib` for fib. Steve 12-28: "For the races, we should be
  alert to any time we inline a function that Roc does not. Even if it's fair
  for us to do it, we need to acknowledge it." Roc's evidence is the raced
  binary's own symbols and calls; a `--debug` build, whose code differs, only
  names its hashes. It prints each of the Roc twin's functions as kept (its
  call sites and callers) or inlined everywhere, Roc's runtime helpers the
  live code calls, each kava function's calls in its x86 beside its twin's
  verdict, and the lines a race report acknowledges. Its header says how
  each is read.
- **`hot_code.shale`**, the library hot_loop.shale, loop_cycles.shale and
  routine_costs.shale use: the counting under callgrind.
- **The bar**, `perf_bar.tsv`: each figure the tools above measure, one
  line per tool, contestant, N and figure, replaced in place by
  `perf_record.shale` with the commit and whether the tree had changes. A
  replaced figure prints what it was, so a regression shows at once. Commit it
  with the change it measured (WORKING.md: where we lead is the bar).
- **`ab_time.shale`**, whether a change made a build faster: two builds of one
  contestant, `a=` and `b=` (a .wasm runs under `host=`), alternating on
  CPU 1, each side's median and the median of b over a, which goes in the
  change's commit. Calibrate the box's noise with an A/A run, the same build
  on both sides: they come out near 1.00, single rounds within about 6%.
  Steve 12-27: race each backend against its past self between the first and
  the final race, not against Roc.
- **`time_range_loop_two_arrays.shale`**, how fast a range loop over one
  array that reads a second runs, the shape a range loop's guard serves:
  `kava_programs/benchmarks/range_loop_two_arrays.kava` at each size in the
  tool's SIZES, timed as each of kava's contestants, its sum held to the one
  the program means: `shale benchmark_tools/time_range_loop_two_arrays.shale runs=3`.
- **The gate's frozen code.** The gate holds each benchmark's wasm module, as
  binaryen's `wasm-dis` prints it, and its x86 executable, as objdump
  disassembles it from its entry, to the program's `.wasm.code` and
  `.x86.code` (Steve 12-27: "Mostly we want to notice when code generation
  changes for any program that we have successfully benchmarked. We don't
  want to regress performance improvements. We certainly can't trust wall
  time in gates."). The whole binary is frozen, shared runtime routines too,
  so a change to one is a reminder of every benchmark. A change fails the gate
  with the diff's start; `refreeze=<name>,<name>` writes the new code (the
  gate's header has the rule). The text is the third-party tools' too: a new
  binaryen or binutils can change it with no change of ours, and then a
  refreeze says so. Roc and wall time stay out of the gate.
- **`contestants.shale`**, the library the racing, timing and counting tools
  use: the gate first, a program's size set in its one copy (`sized`), a
  kava program compiled (`kava_compiled`), how a .wasm runs on each host,
  a kava program's contestants on each engine, the fib race's and the
  rocco race's, Roc's added, and the timing loop both races share
  (`timed_runs`): each contestant on CPU 1 under the timing lock, the first
  line it prints held to the race's oracle, its median given back for the
  race to record under its own name.
- **`verify_fibonacci.js`**, the oracle: F(N) by node's BigInt.
- **`wasm_under_node.mjs`**, the V8 host: a kava .wasm run by node's WASI.
  `contestants.shale` races kava-wasm under it twice, as `kava-wasm-v8`
  (`--no-liftoff`) and `kava-wasm-v8-defaults`, and `ab_time.shale host=v8`
  (or `v8-defaults`) A/Bs under it.

## Third party

- **valgrind's callgrind** (`--dump-instr=yes --branch-sim=yes`): exact
  instruction and branch counts, the same every run. Its mispredicts come
  from a model of a predictor, not this CPU's, so they rank branches but
  don't price them.
- **objdump** (`-M intel`): kava's executable has no sections, so it is read
  as raw bytes at its load address, which `readelf -l` gives
  (`-b binary -m i386:x86-64 --adjust-vma=`).
- **node's `--print-wasm-code`** (V8's own disassembler, in node's release
  build): each wasm function's machine code as V8 compiles it, with its
  address and bytes, and the compiler that made it. With `--smc-check=all`,
  valgrind follows JIT code.
- **xxd** (`-r -p`): hex back into bytes, for objdump.
- **binaryen's `wasm-dis`** (in the opam switch's bin): a benchmark's wasm
  module as text, for the gate's frozen code; `sha256sum` heads the frozen
  x86 text with the executable's hash.
- **wasmtime compile** (`-o x.cwasm`) writes Cranelift's machine code as an
  ELF with one symbol for each wasm function. `wasmtime run --allow-precompiled`
  runs it, under valgrind too.
- **uiCA** (Andreas Abel's model of Intel cores, at `build:uica/uiCA`,
  installed by its `setup.sh`, which needs python3.12-dev) predicts a loop's
  cycles per pass on Cascade Lake (`-arch CLX`). It reports the bottleneck
  (ports, decoder, the decoded-instruction cache, dependencies) and flags
  blocks the JCC erratum keeps out of that cache. It models one straight
  block; `loop_cycles.shale` lays the loop out as one. The sweep over
  alignments matters more than any one number; what it showed for a loop
  belongs in the commit that changed that loop.
