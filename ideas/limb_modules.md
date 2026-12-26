# If kava were built for limb.mjs

*A brainstorm from 12-26, promoted from the essay surface. Nothing here is decided except where Steve's replies at the end say so; q382 revisits it.*

## The JavaScript, as it is

**world/limb.mjs**, the two-bone solver every arm and leg uses:

```js
// A limb of two bones, any body's (an arm: upper arm and forearm; a leg:
// thigh and shin), from its root to its end, the joint between solved so
// each bone keeps its length. The robots' rig draws with it
// (robot_rig.mjs), and the husband's plans place his elbows with it
// (husband/pull_plan.mjs, slide_off_plan.mjs, routine_arms.mjs). Lengths and
// points are in the caller's units (the rig's art units, the plans' metres).
//
//   twoBone(root, end, l1, l2, hint, most?) -> { joint, end }   points [x, y, z]
//     the joint goes out toward `hint` (a direction), square to the line from root to end.
//     An end further than `most` from the root is reached toward, the limb stopping there
//     (`end` the point it reaches); with no `most`, an end past the limb's length throws.
//   planar(a, b, l1, l2, bend) -> { joint, end }   the same in a plane, points { x, y }: `bend`
//     +1 or -1 picks which side the joint goes; an end out of reach is reached toward, the
//     limb stopping half a unit short of straight (the rig's legs)

import { clamp } from "./numbers.mjs";
import { add, sub, mul, dot, len, unit } from "./vectors.mjs";

export function twoBone(root, end, l1, l2, hint, most) {
  let v = sub(end, root), d = len(v), reached = end;
  if (most === undefined) {
    if (d > l1 + l2) throw new Error(`[limb] its end ${d.toFixed(2)} from its root: past its reach (${(l1 + l2).toFixed(2)})`);
  } else if (d > most) { v = v.map((x) => (x * most) / d); d = most; reached = add(root, v); }
  d = Math.max(d, 1e-3);
  const a = (d * d + l1 * l1 - l2 * l2) / (2 * d), h = Math.sqrt(Math.max(0, l1 * l1 - a * a)), n = unit(v);
  const q = sub(hint, mul(n, dot(hint, n))), p = mul(q, 1 / (len(q) || 1));
  return { joint: add(add(root, mul(n, a)), mul(p, h)), end: reached };
}

export function planar(a, b, l1, l2, bend) {
  let dx = b.x - a.x, dy = b.y - a.y;
  let d = Math.hypot(dx, dy);
  const longest = l1 + l2 - 0.5;
  if (d > longest) { dx *= longest / d; dy *= longest / d; d = longest; }
  d = Math.max(d, 1e-3);
  const cos = clamp((l1 * l1 + d * d - l2 * l2) / (2 * l1 * d), -1, 1);
  const th = Math.atan2(dy, dx) + bend * Math.acos(cos);
  return { joint: { x: a.x + l1 * Math.cos(th), y: a.y + l1 * Math.sin(th) }, end: { x: a.x + dx, y: a.y + dy } };
}
```

**world/vectors.mjs**, what it leans on:

```js
// Vectors as plain arrays of numbers ([x, z] or [x, y, z]), any length.
//
//   add(a, b), sub(a, b), mul(a, k), mid(a, b) -> vector
//   dot(a, b), len(a) -> number
//   unit(a) -> a scaled to length 1 (a must not be zero)
//   dot3(a, b), sub3(a, b)   the same for [x, y, z] only, unrolled: for the hot
//                            loops (world/boxes.mjs, draw/cover_order.mjs)

export const add = (a, b) => a.map((v, i) => v + b[i]);
export const sub = (a, b) => a.map((v, i) => v - b[i]);
export const mul = (a, k) => a.map((v) => v * k);
export const mid = (a, b) => a.map((v, i) => (v + b[i]) / 2);
export const dot = (a, b) => a.reduce((s, v, i) => s + v * b[i], 0);
export const len = (a) => Math.hypot(...a);
export const unit = (a) => mul(a, 1 / len(a));
export const dot3 = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
export const sub3 = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
```

**world/ease.mjs**, how a pose moves toward its target:

```js
// Pose numbers ease toward their targets at a bounded rate per second, so
// a pose can't jump either. `rates` maps a key to its most change a second
// (1 for a key it lacks); a number with no value yet, or a target that
// isn't a number, is set at once.
//
//   easeNumbers(cur, target, rates, dt = DT)   moves `cur`'s keys in place

import { DT } from "./clock.mjs";
import { approach } from "./numbers.mjs";

export function easeNumbers(cur, target, rates, dt = DT) {
  for (const k of Object.keys(target)) {
    if (typeof target[k] !== "number") { cur[k] = target[k]; continue; }
    cur[k] = cur[k] === undefined ? target[k] : approach(cur[k], target[k], (rates[k] ?? 1) * dt);
  }
}
```

And **pace/braking.mjs**, one formula that walkers, the dog and the camera all share:

```js
// Braking: the fastest a body can go and still slow to `arriving` (m/s,
// 0 to stop) within `distance`, braking at `decel` with a fifth held in
// reserve (so it never brakes at its limit). Walkers, the dog's corners and
// the camera's head all pace themselves by it. Units are any one length
// and seconds: m and m/s for a walker, radians and rad/s for a camera axis.
//
//   brakingSpeed(decel, distance, arriving = 0) -> speed
export const brakingSpeed = (decel, distance, arriving = 0) => Math.sqrt(arriving ** 2 + 2 * decel * 0.8 * distance);
```

## What limb.mjs is really saying

Read the header again. Half of it is a type signature written as prose: "points `[x, y, z]`", "points `{ x, y }`", "`bend` +1 or -1", "with no `most`, an end past the limb's length throws", "Lengths and points are in the caller's units". The other half is a contract: the joint is "square to the line from root to end", each bone "keeps its length".

So the JavaScript carries four kinds of fact in comments, because it has nowhere else to put them:

1. **Shapes:** a 3D point is an array of three numbers; a 2D point is an object with `x` and `y`. The two functions disagree, and nothing notices.
2. **Choices:** `bend` is a number that must be +1 or -1. `most` is optional, and its absence changes what the function does when the end is out of reach.
3. **Units:** "the caller's units", which means art units in one caller and metres in another.
4. **Failure:** past its reach, `twoBone` throws with a message; `planar` silently reaches toward instead.

A kava optimized for this module is one where each of those four moves out of the comment and into something the compiler holds. Here are the ideas, in the order I'd defend them.

## Idea 1: floats, and the math library kava has to own

The first need is boring and deep: `f64`. limb.mjs is all `sqrt`, `acos`, `atan2`, `cos`, `sin` and `hypot`.

The deep part is kava's oracle discipline. Every program is held byte for byte on three targets. IEEE 754 makes `+`, `-`, `*`, `/` and `sqrt` correctly rounded, so x86's SSE2 and wasm's f64 agree on those. **Nothing standardizes `sin`, `cos`, `acos` or `atan2`.** libm, V8 and wasm hosts each round them their own way in the last bit. So if kava calls the host's trig, the gate's byte-for-byte rule breaks the first time a program prints an angle.

Therefore kava ships its own trig, written in kava from `+ - * / sqrt`: polynomial approximations with argument reduction, the same code on every target. That's GOALS.md's "kava's math library" (ticking_clock and fractal_tree already wait on it), and it gets a reason that is a principle-10 fact: **the meaning of `sin(x)` must be one function, above the backends.** The same goes for printing a float: one shortest round-trip printer (the Ryu idea), in kava or in check's semantics, never `printf`.

The surprise is that determinism, which xmas_card buys with a fixed `DT` and a seeded `random`, kava would get at the instruction level for free once its math is its own. A scene would replay identically on x86, in the browser, and on the VM.

```
const x: f64 = 0.42;          // a literal with a point is an f64
const n: i64 = 3;
const y: f64 = x * n;          // refused: i64 where f64 is wanted
const z: f64 = x * to_f64(n);  // explicit, as with every integer today
```

No implicit mixing, the same rule kava's five integers already follow.

## Idea 2: vec2 and vec3 as value types, borrowed from GPU languages

vectors.mjs represents a vector as an array of any length, and every `add` allocates a new array through `.map`. That's the opposite of what kava wants: kava allocates and never frees, so a vector that lives on the heap is garbage on every frame.

GPU shading languages solved this decades ago. GLSL has `vec3`, HLSL `float3`, WGSL `vec3<f32>`: a fixed-size vector is a *value*, like an integer, held in registers, copied on assignment, never allocated. Component-wise arithmetic is built in, and so are `dot`, `length`, `normalize` and `cross`.

```
const v: vec3 = end - root;            // component-wise, no allocation
const d: f64 = length(v);
const n: vec3 = v / d;                 // a vector divided by a scalar
const q: vec3 = hint - n * dot(hint, n);
const up: f64 = q.y;                   // a component, by name
```

Why I like this for kava in particular:

- **No heap.** A `vec3` is three f64 slots on the VM, three locals or a v128 and a lane on wasm, three xmm registers or one ymm on x86. Programs full of vector math stay garbage-free, which keeps "allocate and never free" honest for a long time.
- **You said GPU features someday.** If kava's vectors already mean what WGSL's mean, a kava function over `vec3` could one day compile to a shader. The types would line up from day one, not be retrofitted.
- **Each target decides.** wasm has SIMD (v128) and x86 has SSE/AVX. Principle 10 says the meaning is component-wise f64, and the lanes are a backend's convention.
- **It closes the shape bug.** `twoBone` takes `[x, y, z]` and `planar` takes `{ x, y }`. In kava they are `vec3` and `vec2`, and passing one for the other is a type refusal.

**The steelman against:** `end - root` on vectors is operator overloading, and you've said you don't like syntax tricks. The answer I'd give: these aren't user-defined overloads. They're the arithmetic of two built-in types, the way `+` already means different instructions for `u8` and `i64`. kava would still refuse operators on records you define. If that doesn't persuade you, the fallback is `add(a, b)` and `scale(a, k)`, which is honest but makes the solver's formulas hard to read next to the geometry they come from.

## Idea 3: closed variants where the JavaScript passes magic numbers

`planar`'s `bend` is "+1 or -1 picks which side the joint goes". In kava that's a two-constructor variant, and the arithmetic sign becomes a function of it:

```
type Bend = Bends_left | Bends_right

function sign(bend: Bend): f64 {
  match bend {
    Bends_left => -1.0,
    Bends_right => 1.0,
  }
}
```

A `bend` of 0, or 2, or a stray NaN, is no longer representable, and every match on `Bend` is exhaustive: the allow-list you asked for this afternoon, applied to user code.

`twoBone`'s optional `most` is worse: one argument's *absence* changes the function from "throws" to "reaches toward". Two behaviours behind one name. kava would make them two functions with two honest names:

```
function twoBone(root: vec3, end: vec3, bones: Bones, hint: vec3): Limb3
function twoBoneToward(root: vec3, end: vec3, bones: Bones, hint: vec3, most: f64): Limb3
```

and no optional parameters at all (explicit over convenient). JavaScript's `dt = DT` default in ease.mjs goes the same way: the caller passes the tick, or there's a second name.

The results get names too. `{ joint, end }` is an anonymous object in JS; in kava it's a declared record, and so is the pair of bone lengths, which the JS passes as two loose numbers in a fixed order (`l1, l2`, easy to swap):

```
type Bones = { upper: f64, lower: f64 }
type Limb3 = { joint: vec3, end: vec3 }
```

## Idea 4: the throw becomes a stated requirement

`twoBone` throws "`[limb] its end ... past its reach`". That's a precondition the caller is supposed to keep, discovered at run time with a message. Rattle writes these as `requires` and proves them. kava could start where kava always starts, with a trap, and keep the door open to the proof:

```
function twoBone(root: vec3, end: vec3, bones: Bones, hint: vec3): Limb3
  requires distance(root, end) <= bones.upper + bones.lower
{
  ...
}
```

At first `requires` is just a checked line that traps with the function's name and the failed condition, exactly like `expect` today ("kava: twoBone requires distance(root, end) <= bones.upper + bones.lower; got 1.93 > 1.80"). It's better than a throw for three reasons: it sits in the signature where a caller reads it; its message is written once, by the compiler, from the expression; and it states the contract the header comment states today, so the comment can go. Later, if kava ever earns static checking, the `requires` line is already where a prover would look.

## Idea 5: units, in three strengths

"Lengths and points are in the caller's units." braking.mjs is starker: "Units are any one length and seconds: m and m/s for a walker, radians and rad/s for a camera axis." Units are the most-commented fact in xmas_card. Three strengths kava could pick:

**Weak: named float types.** `type Metres = f64` as a distinct type (Rust's newtype, Haskell's `newtype`), so a `Metres` can't be passed where `Radians` is wanted. Arithmetic within one type is allowed; mixing needs a conversion. Cheap, and it catches the swapped-arguments bug. But `speed * time` is metres-per-second times seconds, and named types can't say what that gives without a hand-written function.

**Strong: dimensions, as F# does.** `f64<m>`, `f64<m/s>`, `f64<s>`, and the compiler multiplies dimensions: `f64<m/s> * f64<s>` is `f64<m>`. Then braking.mjs becomes a theorem:

```
function brakingSpeed(decel: f64<m/s^2>, distance: f64<m>, arriving: f64<m/s>): f64<m/s> {
  return sqrt(arriving * arriving + 2.0 * decel * 0.8 * distance);
}
```

The compiler checks that the square root of m²/s² is m/s. Beautiful. But notice the catch: braking.mjs is *generic over units*. The camera calls it with radians. F# handles that with unit variables (`f64<'u/s^2>`), and now kava has a type-level algebra with variables: principle 8's warning ("fancy types cost") in its purest form.

**Middle: dimensions without variables.** Strong units, but a function generic over units is written twice, or takes plain `f64`. braking would have a metres version and a radians version, each one line.

My lean, for the brainstorm: **weak first** (named float types), because it's an allow-list the existing checker already knows how to be, and it fixes the bug that actually bites in xmas_card (an art unit passed where a metre was meant). Dimensions are tempting, and I'd want a program that motivates them.

## Idea 6: for ease.mjs, arrays indexed by a closed variant

ease.mjs is the module kava would change most. It loops over `Object.keys(target)`, skips values whose `typeof` isn't `"number"`, and looks rates up by string with a default of 1. That's reflection, stringly-typed keys and a runtime type test. None of it survives kava's rules, and none of it should.

The pose has a fixed set of joints. So name them as a closed variant, and give kava Pascal's and Ada's oldest good idea: **an array indexed by an enumeration**, whose length is the variant's constructor count and whose index can't be out of bounds:

```
type Joint = Hip | Lean | Rise | Knee | Elbow | Wrist

type Pose = f64[Joint]          // one f64 per Joint, no more, no fewer

const RATES: f64[Joint] = [
  Hip => 0.8, Lean => 1.5, Rise => 1.0, Knee => 2.0, Elbow => 3.0, Wrist => 4.0,
];

function ease(current: Pose, target: Pose, dt: f64<s>): void {
  for joint in Joint {
    current[joint] = approach(current[joint], target[joint], RATES[joint] * dt);
  }
}
```

What this buys:

- **The literal is exhaustive.** Leave out `Wrist` from `RATES` and it's refused. Add a joint to `Joint` and every literal that must decide is named by the build: your "exhaustive matches that help us find failures", for data instead of code.
- **No bounds trap.** `current[joint]` can't be out of bounds, so the trap from this evening's column never fires for it, and a backend can drop the check.
- **No default.** JavaScript's `rates[k] ?? 1` (a missing rate silently becomes 1) can't be written.
- **The non-number case is gone.** ease.mjs skips keys whose value isn't a number because poses mix numbers with other things. In kava those other things live in another field of a record, typed.
- **It's fixed-size**, so it is today's fixed-arrays column plus a different index type. No allocator.

`for joint in Joint` is the one new loop form: iteration over a closed variant's constructors in declaration order. It is an allow-list by construction.

## The whole sketch: limb.kava

Everything above, in one module. I've kept the JavaScript's names where they're good.

```
// limb.kava: a limb of two bones, any body's, from its root to its end,
// the joint between solved so each bone keeps its length.

import { vec2, vec3, dot, length, normalize, distance, sqrt, acos, cos, sin, atan2, clamp, max } from "kava:math";

type Bones = { upper: f64, lower: f64 }
type Limb3 = { joint: vec3, end: vec3 }
type Limb2 = { joint: vec2, end: vec2 }
type Bend = Bends_left | Bends_right

function reach(bones: Bones): f64 {
  return bones.upper + bones.lower;
}

function sign(bend: Bend): f64 {
  match bend {
    Bends_left => -1.0,
    Bends_right => 1.0,
  }
}

// The joint goes out toward hint, square to the line from root to end.
function twoBone(root: vec3, end: vec3, bones: Bones, hint: vec3): Limb3
  requires distance(root, end) <= reach(bones)
{
  return solved(root, end, end - root, bones, hint);
}

// An end further than most from the root is reached toward, the limb
// stopping there.
function twoBoneToward(root: vec3, end: vec3, bones: Bones, hint: vec3, most: f64): Limb3 {
  const v: vec3 = end - root;
  const d: f64 = length(v);
  if (d <= most) {
    return solved(root, end, v, bones, hint);
  }
  const short: vec3 = v * (most / d);
  return solved(root, root + short, short, bones, hint);
}

function solved(root: vec3, end: vec3, v: vec3, bones: Bones, hint: vec3): Limb3 {
  const d: f64 = max(length(v), 0.001);
  const a: f64 = (d * d + bones.upper * bones.upper - bones.lower * bones.lower) / (2.0 * d);
  const h: f64 = sqrt(max(0.0, bones.upper * bones.upper - a * a));
  const n: vec3 = v / d;
  const q: vec3 = hint - n * dot(hint, n);
  const p: vec3 = q / max(length(q), 0.001);
  return { joint: root + n * a + p * h, end: end };
}

// The same in a plane; an end out of reach is reached toward, stopping
// half a unit short of straight.
function planar(a: vec2, b: vec2, bones: Bones, bend: Bend): Limb2 {
  const longest: f64 = reach(bones) - 0.5;
  const v0: vec2 = b - a;
  const d0: f64 = length(v0);
  const v: vec2 = d0 > longest ? v0 * (longest / d0) : v0;
  const d: f64 = max(min(d0, longest), 0.001);
  const c: f64 = clamp((bones.upper * bones.upper + d * d - bones.lower * bones.lower) / (2.0 * bones.upper * d), -1.0, 1.0);
  const th: f64 = atan2(v.y, v.x) + sign(bend) * acos(c);
  return { joint: a + vec2(cos(th), sin(th)) * bones.upper, end: a + v };
}
```

Things I'd point out in it:

- **The header comment shrank** to the geometry. Shapes, choices, units of failure and the reach rule all moved into types, a variant, a `requires` and two names.
- **One difference from the JS is a bug fix.** In the JavaScript, `p = mul(q, 1 / (len(q) || 1))`: if `hint` is parallel to the limb, `len(q)` is 0 and the "`|| 1`" quietly divides by 1, giving a zero vector and a joint on the line. I wrote `max(length(q), 0.001)` to show the line, but a kava version would rather say what it means: a `requires` that the hint isn't parallel, or a fallback direction. The sketch exposes the choice the JS hid.
- **Every `let` became `const`,** and kava's new rule would refuse otherwise. The JS's `let v, d, reached` are reassigned in one branch; kava says it with an early `return`, which reads better anyway.
- **No allocation anywhere.** Records and vectors are values. This module would run inside a frame loop with zero garbage, on all three targets.

## What I'd build first, if any of this survives

In the order programs would motivate it, smallest first:

1. **`f64` and kava's own math library** (`sqrt` from the hardware; `sin`, `cos`, `atan2` and `acos` in kava; one float printer). ticking_clock and fractal_tree already wait for it.
2. **Records as values,** declared types with named fields, copied on assignment. This is Bones and Limb3.
3. **Closed variants and `match`** in user code: Bend.
4. **vec2 and vec3** as built-in value types.
5. **`requires`.** Small once `expect` exists; it's `expect` moved into the signature.
6. **Arrays indexed by a variant**, and `for joint in Joint`: ease.kava.
7. **Named float types.** Units, weak strength.
8. **`import`,** without which none of this composes into the library of tiny modules that is the whole point.

## Where I'd most like your push-back

1. **Vector operators.** Is `end - root` on `vec3` a syntax trick to you, or the arithmetic of a built-in type?
2. **Units.** Named float types first, or does braking.mjs's elegance under dimensions tempt you enough to want the algebra?
3. **The math library.** Am I right that byte-for-byte oracles force kava to own its trig, or would you rather the gate compare floats with a tolerance and let each target use its host's?

## Steve's replies (12-26)

- On "The steelman against: end - root on vectors is operator overloading, and you've said you…": "Yes, I would definitely relax my stance here for this very compelling use case!"
- On "Therefore kava ships its own trig, written in kava from + - * / sqrt: polynomial…": "I definitely agree here! Trig is boring but so useful. And I would consider making these true first-class citizens, so sin instead of math_sin. We would get into the naming details later, of course."
- On "planar's bend is "+1 or -1 picks which side the joint goes". In kava that's a…": "Yup, and of course I like these from Elm, Roc, and OCaml."
- On "twoBone throws "[limb] its end ... past its reach". That's a precondition the caller is…": "In the roc-js-interpreter we had requires/ensures. It was a little buggy but it was the same idea. Of course this goes way back to Ada (1980) and probably earlier."
- On "My lean, for the brainstorm: weak first (named float types), because it's an allow-list…": "We used opaque types pretty well in the Roc version of the Safari app. We didn't go as far as F#, which is probably a bit of overkill. Just having named float types is a pretty huge win IMHO."
- On "The pose has a fixed set of joints. So name them as a closed variant, and give kava…": "haha another Ada shout-out!"
- On "The pose has a fixed set of joints. So name them as a closed variant, and give kava…": "Another wacky idea: instead of Python being our fourth backend, we could have Pascal as our fourth backend! I would only do that if we can find a free Pascal runtime, which I'm sure is out there somewhere."
- On "Things I'd point out in…": "I love it!"
- On "f64 and kava's own math library (sqrt from the hardware; sin, cos, atan2 and acos in…": "agree 100% on this. It's a good way to start to get builtins rolling. It also will be useful for the soccer demo and the playground."
- On "Vector operators. Is end - root on vec3 a syntax trick to you, or the arithmetic of a…": "no, I like it. It's also good to have one truly unique feature in a language. (insofar as anything can be unique...maybe outside-the-mainstream is more accurate)"
- On "Units. Named float types first, or does braking.mjs's elegance under dimensions tempt you…": "The F# approach feels a bit too overkill. I think the major leap is just to get away from u64 and friends. We have already proven that with some other apps like safari."
- On "The math library. Am I right that byte-for-byte oracles force kava to own its trig, or…": "I'm still a bit undecided on that. There's nothing sacred about byte-for-byte; it's a convenience to have it, but it's not impossible to use epsilons. Speed is kind of important too."

Queued: q381 (f64 and kava's own trig, after the fib race) and q382 (revisit this brainstorm).
