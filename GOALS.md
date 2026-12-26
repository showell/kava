# Goals: the kava programs we want to run

Every goal is a kava program that runs on all three targets (wasm, x86 and
the VM's opcodes). Steve, 12-26:

- **Test programs.** Each one always runs. The first prints `j` as eleven
  (`let i = 1; let j = 10 + i; print_line(j)`); it "will never be seen in
  playground or a benchmark, but it's a program that always needs to
  run."
- **Playground programs.** "We need all of our playground programs to run
  (eventually)."
- **Benchmarks.** "We will eventually run benchmarks against Roc. Do not
  invest in anything benchmark-related until we pass major correctness
  milestones." That holds for folders too: there is none for benchmarks.
