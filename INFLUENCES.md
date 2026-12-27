# Influences

Where kava's built features come from, so an agent can guess how a new one
should behave. A line lands with its feature, never ahead of it; the
decisions themselves live in WORKING.md.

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
- **Overflow and division by zero trap**: Rust's debug builds, Zig's safe
  modes and Roc. Arithmetic never wraps silently.
- **Arrays, `T[]` for each integer type `T`**: TypeScript's spelling for
  the type and JavaScript's for the literal, `.length` and `a[i]`. An index
  out of bounds traps, as in Rust, Go and Java; JavaScript's `undefined` has
  no place in kava.
- **`for (const i of range(lo, hi))`**: JavaScript's `for...of` spelling,
  Python's half-open `range(lo, hi)` (not JavaScript: JS has no `range`), and
  Zig's `for (lo..hi)`, whose bounds are evaluated once and whose counter is
  immutable.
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
