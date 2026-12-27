# Influences

Where kava's built features come from, so an agent can guess how a new one
should behave. A line lands with its feature, never ahead of it; the
decisions themselves live in WORKING.md. One of them shapes every line here:
kava's subset has no holes, so a type goes everywhere its kind goes
(WORKING.md, the standing call "No holes").

- **Syntax: semicolons, braces, `function`, `while`, `if`/`else`, the
  ternary, `==` and `!=`**: JavaScript and C, for familiarity. A kava
  program reads as JavaScript wherever kava has the feature.
- **Type annotations, `name: type` and `): type`**: TypeScript's spelling.
  Unlike TypeScript, kava requires them and infers nothing.
- **`const` and `let`**: JavaScript's spelling, Zig's strictness. A
  `const` is never assigned again, and a `let` that nothing assigns
  again is refused, as Zig refuses a `var` that is never mutated.
- **Integer types `u8`, `u32`, `i32`, `u64`, `i64`**: Rust and Zig's
  names, and Roc's fixed-width integers. Machine integers, never a
  JavaScript number.
- **A literal takes its integer from where it stands**: the declared type of
  a binding, an argument or a return, or the other operand of an operation
  or a `range`, as Rust's integer literals and Zig's `comptime_int` do.
  Inside an operation only 0, 1 and 2 stand bare; any other number is a
  named const. A literal with nothing to take a type from is refused, where
  Rust would default to `i32`.
- **Overflow and division by zero trap**: Rust's debug builds, Zig's safe
  modes and Roc. Arithmetic never wraps silently.
- **Arrays, `T[]` for each integer type `T`**: TypeScript's spelling for
  the type and JavaScript's for the literal, `.length` and `a[i]`. An index
  out of bounds traps, as in Rust, Go and Java; JavaScript's `undefined` has
  no place in kava.
- **`for (const i of range(lo, hi))`**: JavaScript's `for...of` spelling
  and Python's half-open `range(lo, hi)` (not JavaScript, which has no
  `range`), with Rust's `for i in lo..hi` meaning: the bounds are evaluated
  once, the counter is a fresh constant each pass, and it is gone after the
  loop (Zig's `for (lo..hi) |i|` is the same). `x[i]` under
  `range(lo, x.length)`, lo a literal or a length, needs no bounds check, as Rust's and Go's compilers
  drop one for `0..v.len()`; kava reads that off the loop's syntax
  instead of inferring it.
- **`print` beside `print_line`**: Rust's `print!` and `println!`, the
  newline in the name.
- **`a.push(v)`**: Rust's `Vec::push` (Steve 12-26: "we basically went with
  Rust as the influence"), a void statement that grows the array in place,
  not JavaScript's push, which gives the new length. Running out of memory
  traps, as Rust's allocation failure aborts.
- **`expect`**: Roc's `expect`, a check that ends the program with what
  it got and what it wanted.
- **A function sees the top-level consts above it, and nothing else of
  main's**: Shale's rule.
- **Refusals name the place and the right form** (`declare it const`):
  Shale's refusals.
