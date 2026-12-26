# Goals: the kava programs we want to run

Every goal is a kava program that runs on all three targets (wasm, x86 and
the VM's opcodes). Steve, 12-26:

- **Test programs.** Each one always runs. The first prints `j` as eleven
  (`test_programs/j11_i64.kava`); it "will never be seen in
  playground or a benchmark, but it's a program that always needs to
  run."
- **Playground programs.** "We need all of our playground programs to run
  (eventually)." They are copied over from day one and double as the
  first refusal tests (Steve 12-26: "I want the playground programs to
  double as our refusal tests at first. All 21 programs should be refused
  as soon as your parser hits a keyword that we don't recognize."). Each
  has its hand-written expected outcome beside it: today a refusal at its
  first unrecognized keyword, and its output once the columns it needs
  land. The playground stays flat. ticking_clock and fractal_tree need
  kava's math library; how a program gets a library is designed when their
  column needs it (kava-compiler pasted it in front with a `.program`
  recipe, which stays behind). They live in `kava_programs/playground_targets/`;
  `kava_programs/playground/` holds only the programs the playground page
  offers today (Steve 12-26: "yes, move them to playground_targets").
- **Benchmarks.** "We will eventually run benchmarks against Roc. Do not
  invest in anything benchmark-related until we pass major correctness
  milestones." That holds for folders too: there is none for benchmarks.
