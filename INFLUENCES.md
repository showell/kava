# Influences

Where kava's built features come from, so an agent can guess how a new one
should behave. A line lands with its feature, never ahead of it; the
decisions themselves live in WORKING.md. One of them shapes every line here:
kava's subset has no holes, so a type goes everywhere its kind goes
(WORKING.md, the rule "No holes").

- **Syntax: semicolons, braces, `function`, `while`, `if`/`else`, the
  ternary, `==` and `!=`**: JavaScript and C, for familiarity. A kava
  program reads as JavaScript wherever kava has the feature.
- **Type annotations, `name: type` and `): type`**: TypeScript's spelling.
  Unlike TypeScript, kava requires them and infers nothing.
- **`const` and `let`**: JavaScript's spelling, Zig's strictness. A
  `const` is never assigned again, and a `let` that nothing assigns
  again is refused, as Zig refuses a `var` that is never mutated. A
  scalar `const` may stand inside an `if`'s branch or a loop's body, bound
  to the end of that block as in JavaScript. An array is a top-level
  `const` for now, and a `let` stands only at a function's or the
  program's top, a provisional refusal (WORKING.md, section 3).
- **Integer types `u8`, `u32`, `i32`, `u64`, `i64`**: Rust and Zig's
  names, and Roc's fixed-width integers. Machine integers, never a
  JavaScript number.
- **`f64`**: IEEE 754 binary64, named as in Rust and Zig. NaN and the
  infinities are values, and nothing traps, as in every IEEE language.
- **`(a + b) * c`**: parentheses group an expression as in JavaScript: a
  group of a value is an operand, so it stands wherever an operand does,
  `-(a + b)` negates it, it may hold a `?:`, and it may pass an array argument
  (`f((xs))`). A group is not an operation for the bare-literal rule, so
  `const h: f64 = (0.5);` stands, while a group inside an operation holds
  its literals to the rule, so `x * (3.5)` is refused. A group of a
  condition, `not (a < b or c < d)`, stands wherever a condition does.
- **`and`, `or` and `not`**: Python's words for JavaScript's `&&`, `||` and
  `!`, taken as kava-rust has them. They join conditions, never
  values: `not` binds tighter than `and`, `and` tighter than `or`, and a
  comparison tighter than all three. `and` and `or` short-circuit as in every
  C-family language, so a right operand runs only when the left doesn't
  decide. `not` negates a condition, so `not (nan < 1.0)` holds.
- **`-x`**: JavaScript's unary minus, on i32, i64 and f64 and binding tighter
  than any operator. Negating an integer's least value traps, as `0 - x`
  would; an unsigned type has no negation.
- **Conversions**: Rust's `From` for widening, spelled `to_T` (`to_u32`,
  `to_i32`, `to_u64`, `to_i64`, and `to_f64` from any integer), and a function named for its meaning where the value changes
  (`round_to_i64`, to nearest with ties to even, as IEEE rounds;
  `truncate_to_i64`, toward zero, as C's `trunc` and Rust's `as i64`, trapping
  where Rust saturates). Nothing
  converts implicitly or by default: a conversion with no function is refused.
- **`sqrt(x)`**: C's and GLSL's name, a first-class builtin, not
  JavaScript's `Math.sqrt`.
- **`sin(x)`, `cos(x)`, `atan2(y, x)` and `acos(x)`**: C's names, beside
  `sqrt` in every program's scope, not JavaScript's `Math.sin`; `atan2`
  takes y first, in C's order. They are kava source, in kava's library,
  compiled with each program that names them.
- **`PI`**: the value of C's `M_PI` (POSIX's, not standard C's, which has
  no π), the f64 nearest π, in kava's library beside `sin` and `cos`.
- **`sin` and `cos`'s algorithm**: FreeBSD msun's, fdlibm's maintained
  descendant: its kernels `__kernel_sin` and `__kernel_cos`, on an argument
  reduced by Cody–Waite rounds from its `e_rem_pio2.c`. kava takes rounds 1
  and 2 always and round 3 only where it is exact, when round 2 leaves less
  than 2^-50 of x. Past 2^20·π/2, about msun's medium bound, they give NaN,
  as for the infinities, where C's would reduce further.
- **`atan2` and `acos`'s algorithm**: msun's `s_atan.c`, `e_atan2.c` and
  `e_acos.c`, with each high-word test as an f64 comparison. atan2's two
  shortcuts are kava's own cutoffs, |y/x| past 2^60 and below 2^-60, where
  msun compares exponents. acos clears its square root's low bits by a
  Veltkamp split instead of msun's `SET_LOW_WORD`, and tests |x| < 1 first,
  so NaN fails every test and gives NaN.
- **`abs(x)`**: GLSL's, Rust's and JavaScript's name for f64's absolute value
  (C spells it `fabs`; C's `abs` is the integer one), kava source in kava's
  library beside `sin`.
- **A library name starting with `_` is the library's own**: Dart's
  library-private names. A program can't see it, and may bind the same
  name for itself.
- **The printer**: C's `%.16e`, 17 digits that read back as the same f64,
  except that NaN prints `nan` whatever its sign, where glibc's `%.16e`
  would print `-nan`.
- **No `%` on f64**: unlike JavaScript, C's `fmod` and Rust.
- **An integer literal takes its integer type from where it stands**: the
  declared type of a binding, an argument or a return, the other side of a
  comparison (in an `if`, a `while` or an `expect`) or of a `range`'s
  bounds, or the other operand of an operation, as Rust's integer literals and
  Zig's `comptime_int` do. A literal with a point is an f64, and a leading
  `-` makes a literal negative, so a signed type's least value is a
  literal. Inside an operation only 0, 1 and 2, or 0.0, 1.0 and 2.0,
  negated or not, stand bare, grouped or not; any other number is a named
  const. An
  integer literal with nothing to take a type from is refused, where Rust
  would default to `i32`.
- **Integer overflow and integer division by zero trap**: Rust's debug
  builds, Zig's safe modes and Roc. Integer arithmetic never wraps silently.
- **Arrays, `T[]` for each scalar type `T`, the integers and `f64`**:
  TypeScript's spelling for the type and JavaScript's for the literal,
  `.length` and `a[i]`. An index out of bounds traps, as in Rust, Go and
  Java; JavaScript's `undefined` has no place in kava.
- **`for (const i of range(lo, hi))`**: JavaScript's `for...of` spelling
  and Python's half-open `range(lo, hi)` (not JavaScript, which has no
  `range`), with Rust's `for i in lo..hi` meaning: the bounds are evaluated
  once, the counter is a fresh constant each pass, and it is gone after the
  loop (Zig's `for (lo..hi) |i|` is the same). `x[i]` under
  `range(lo, x.length)`, lo a literal or a length, needs no bounds check, as Rust's and Go's compilers
  drop one for `0..v.len()`; kava reads that off the loop's syntax
  instead of inferring it.
- **`break` and `continue`**: JavaScript's and C's, taken as kava-rust has
  them. Each belongs to the loop it is written in, so an inner loop's jumps
  leave the outer loop running; a `continue` in a range loop still steps
  the counter, as a C `for` runs its step; and neither takes a label. Each
  is only valid inside a loop, and a function's body is outside every loop,
  even when the function is called from one. Code after a `return`, a
  `break` or a `continue`, or after an `if` whose arms all end in one, is
  refused as unreachable, in kava-rust's words, as Java refuses an
  unreachable statement.
- **A limit on nesting**: blocks nest only so deep, as kava-rust has it, and
  a block past the limit is refused at its `{` in kava-rust's words, as
  Python refuses too many statically nested blocks. A function's body
  starts again at the top, and an `else if` nests its `if` one level deeper.
- **`print` beside `print_line`**: Rust's `print!` and `println!`, the
  newline in the name.
- **`line(x1, y1, x2, y2)`**: p5.js's `line`, as kava's earlier playground had it; the canvas's
  coordinates, origin top left, y down.
- **`a.push(v)`**: Rust's `Vec::push` (Steve 12-26: "we basically went with
  Rust as the influence"), a void statement that grows the array in place,
  not JavaScript's push, which gives the new length. Running out of memory
  traps, as Rust's allocation failure aborts.
- **`expect`**: Roc's `expect`, a check that ends the program with what
  it got and what it wanted.
- **A function sees the top-level consts above it, and nothing else of
  main's**: Shale's rule.
- **Refusals name the place and the right form**:
  Shale's refusals.
