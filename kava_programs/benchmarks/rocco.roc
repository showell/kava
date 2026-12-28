# rocco.roc: the rocco race's Roc twin of kava's
# kava_programs/benchmarks/rocco.kava, built from kava-compiler's
# benchmark_roc_programs/rocco_wasm.roc (roc-js-interpreter's rocco.roc) with
# the definitions its main reaches from RoccoVector.roc, RoccoRotation.roc and
# RoccoPose.roc (Rocco's packages/linalg/ Vec3, Quat and Pose at b1194ae, in
# F64) inlined, every expression in Rocco's order. One frame of Rocco's 3D game
# math, Braeden Foster's engine, run ROUNDS times over NODES poses in a binary
# tree and POINTS points; it prints the checksum alone, the sum of every
# frame's betweens' four components and moved points' three, times a million,
# truncated toward zero. ROUNDS, NODES and POINTS are the run's arguments,
# since Roc runs at compile time any call whose arguments are all known then.

## A point or a direction in 3D.
Vector : {
	x : F64,
	y : F64,
	z : F64,
}

## (0, 0, 0).
vector_zero : Vector
vector_zero = {
	x: 0.0,
	y: 0.0,
	z: 0.0,
}

## `left + right`, one axis at a time.
vector_add : Vector, Vector -> Vector
vector_add = |left, right| {
	x: left.x + right.x,
	y: left.y + right.y,
	z: left.z + right.z,
}

## Multiplies each axis by `factor`.
vector_scale : Vector, F64 -> Vector
vector_scale = |vector, factor| {
	x: vector.x * factor,
	y: vector.y * factor,
	z: vector.z * factor,
}

## The dot product.
vector_dot : Vector, Vector -> F64
vector_dot = |left, right| left.x * right.x + left.y * right.y + left.z * right.z

## The cross product, right-handed: `cross(x, y)` is `z`.
vector_cross : Vector, Vector -> Vector
vector_cross = |left, right| {
	x: left.y * right.z - left.z * right.y,
	y: left.z * right.x - left.x * right.z,
	z: left.x * right.y - left.y * right.x,
}

## The length.
vector_length : Vector -> F64
vector_length = |vector| vector_dot(vector, vector).sqrt()

## Length 1 in the same direction; zero stays zero.
vector_normalize : Vector -> Vector
vector_normalize = |vector| {
	size = vector_length(vector)
	if size == 0.0 {
		vector_zero
	} else {
		vector_scale(vector, 1.0 / size)
	}
}

## A rotation as a unit quaternion.
Rotation : {
	x : F64,
	y : F64,
	z : F64,
	w : F64,
}

## No rotation.
rotation_identity : Rotation
rotation_identity = {
	x: 0.0,
	y: 0.0,
	z: 0.0,
	w: 1.0,
}

## The two turns as one: `inner` first, then `outer`.
rotation_multiply : Rotation, Rotation -> Rotation
rotation_multiply = |outer, inner| {
	x: outer.w * inner.x + outer.x * inner.w + outer.y * inner.z - outer.z * inner.y,
	y: outer.w * inner.y - outer.x * inner.z + outer.y * inner.w + outer.z * inner.x,
	z: outer.w * inner.z + outer.x * inner.y - outer.y * inner.x + outer.z * inner.w,
	w: outer.w * inner.w - outer.x * inner.x - outer.y * inner.y - outer.z * inner.z,
}

## The shortest turn that sends `from` to `to`, both unit length.
rotation_between : Vector, Vector -> Rotation
rotation_between = |from, to| {
	scalar = 1.0 + vector_dot(from, to)
	if scalar < 0.000001 {
		side = if from.x.abs() < 0.9 {
			{
				x: 1.0,
				y: 0.0,
				z: 0.0,
			}
		} else {
			{
				x: 0.0,
				y: 0.0,
				z: 1.0,
			}
		}
		axis = vector_normalize(vector_cross(from, side))
		{
			x: axis.x,
			y: axis.y,
			z: axis.z,
			w: 0.0,
		}
	} else {
		crossed = vector_cross(from, to)
		# Rocco's one sum, left to right, its first three terms named.
		crossed_squared = crossed.x * crossed.x + crossed.y * crossed.y + crossed.z * crossed.z
		norm = (crossed_squared + scalar * scalar).sqrt()
		{
			x: crossed.x / norm,
			y: crossed.y / norm,
			z: crossed.z / norm,
			w: scalar / norm,
		}
	}
}

## Turns `vector` by `turn`, which must be unit length.
rotation_rotate : Vector, Rotation -> Vector
rotation_rotate = |vector, turn| {
	axis_part = {
		x: turn.x,
		y: turn.y,
		z: turn.z,
	}
	twice_cross = vector_scale(vector_cross(axis_part, vector), 2.0)
	vector_add(
		vector,
		vector_add(
			vector_scale(twice_cross, turn.w),
			vector_cross(axis_part, twice_cross),
		),
	)
}

## A position and a rotation.
Pose : { position : Vector, rotation : Rotation }

## The world Pose of `local`, given in the space of `parent`: it turns by
## `local.rotation` first, then by `parent.rotation`.
pose_compose : Pose, Pose -> Pose
pose_compose = |parent, local| {
	position: vector_add(
		parent.position,
		rotation_rotate(local.position, parent.rotation),
	),
	rotation: rotation_multiply(parent.rotation, local.rotation),
}

## The Park-Miller generator's modulus: every product is below 2^46.
modulus : U64
modulus = 2147483647

## The generator's next seed.
next_seed : U64 -> U64
next_seed = |seed| (seed * 16807) % modulus

## A seed as a number from -1 up to 1.
unit_of : U64 -> F64
unit_of = |seed| seed.to_f64() / 1073741823.5 - 1.0

## Not Rocco's: `vector_normalize`'s shape over a quaternion's four components.
normalized_turn : Rotation -> Rotation
normalized_turn = |turn| {
	length = (turn.x * turn.x + turn.y * turn.y + turn.z * turn.z + turn.w * turn.w).sqrt()
	if length == 0.0 {
		rotation_identity
	} else {
		{
			x: turn.x / length,
			y: turn.y / length,
			z: turn.z / length,
			w: turn.w / length,
		}
	}
}

## The scene's four lists: each node's local pose, its spin and its axis, and
## every point.
Scene : {
	locals : List(Pose),
	spins : List(Rotation),
	axes : List(Vector),
	points : List(Vector),
}

item_at : List(a), U64 -> a
item_at = |items, place|
	match items.get(place) {
		Ok(item) => item
		Err(_) => crash "no item at ${place.to_str()}"
	}

## `poses` with `pose` at `place`, which must be there.
pose_set : List(Pose), { place : U64, pose : Pose } -> List(Pose)
pose_set = |poses, { place, pose }|
	match poses.set(place, pose) {
		Ok(written) => written
		Err(OutOfBounds) => crash "no item at ${place.to_str()} to set"
	}

## The next `count` numbers of the generator from `seed`, and the seed after.
draws : U64, U64 -> { numbers : List(F64), seed : U64 }
draws = |seed, count| {
	var $seed = seed
	var $numbers = List.with_capacity(count)
	var $k = 0
	while $k < count {
		$seed = next_seed($seed)
		$numbers = $numbers.append(unit_of($seed))
		$k = $k + 1
	}
	{ numbers: $numbers, seed: $seed }
}

vector_at : List(F64), U64 -> Vector
vector_at = |numbers, place| {
	x: item_at(numbers, place),
	y: item_at(numbers, place + 1),
	z: item_at(numbers, place + 2),
}

scene : U64, U64 -> Scene
scene = |nodes, points| {
	var $seed = 20261128
	var $locals = []
	var $spins = []
	var $axes = []
	var $points = []
	var $i = 0
	while $i < nodes {
		drawn = draws($seed, 15)
		$seed = drawn.seed
		numbers = drawn.numbers
		position = vector_at(numbers, 0)
		from = vector_normalize(vector_at(numbers, 3))
		to = vector_normalize(vector_at(numbers, 6))
		$locals = $locals.append({ position, rotation: rotation_between(from, to) })
		nudge = vector_scale(vector_at(numbers, 9), 0.05)
		nudged = vector_normalize(vector_add(to, nudge))
		$spins = $spins.append(rotation_between(to, nudged))
		$axes = $axes.append(vector_normalize(vector_at(numbers, 12)))
		$i = $i + 1
	}
	var $j = 0
	while $j < points {
		drawn = draws($seed, 3)
		$seed = drawn.seed
		$points = $points.append(vector_at(drawn.numbers, 0))
		$j = $j + 1
	}
	{
		locals: $locals,
		spins: $spins,
		axes: $axes,
		points: $points,
	}
}

## What a frame changes: the local and world poses.
Poses : {
	locals : List(Pose),
	worlds : List(Pose),
}

## What a frame gives back: the local and world poses, and what it adds to the
## checksum.
Frame : {
	locals : List(Pose),
	worlds : List(Pose),
	sum : F64,
}

## What a frame only reads: the scene's lists and the two sizes.
Fixed : {
	given : Scene,
	nodes : U64,
	points : U64,
}

## One frame: the locals turned, the world poses composed, and what the round
## adds to the checksum. The locals and worlds go in and out on their own, not
## inside the scene, so each is the one reference to its list and `set`
## writes it in place; the scene's lists are only read. Each frame's sum
## starts at 0.
frame : Poses, Fixed -> Frame
frame = |{ locals, worlds }, { given, nodes, points }| {
	var $sum = 0.0
	var $locals = locals
	var $worlds = worlds
	var $i = 0
	while $i < nodes {
		local = item_at($locals, $i)
		turned = normalized_turn(rotation_multiply(local.rotation, item_at(given.spins, $i)))
		$locals = pose_set(
			$locals,
			{ place: $i, pose: { position: local.position, rotation: turned } },
		)
		$i = $i + 1
	}
	$worlds = pose_set($worlds, { place: 0, pose: item_at($locals, 0) })
	$i = 1
	while $i < nodes {
		composed = pose_compose(item_at($worlds, ($i - 1) // 2), item_at($locals, $i))
		$worlds = pose_set($worlds, { place: $i, pose: composed })
		$i = $i + 1
	}
	$i = 0
	while $i < nodes {
		world = item_at($worlds, $i)
		turn = rotation_between(
			vector_normalize(world.position),
			rotation_rotate(item_at(given.axes, $i), world.rotation),
		)
		$sum = $sum + turn.x + turn.y + turn.z + turn.w
		$i = $i + 1
	}
	var $j = 0
	while $j < points {
		world = item_at($worlds, $j % nodes)
		moved = vector_add(
			world.position,
			rotation_rotate(item_at(given.points, $j), world.rotation),
		)
		$sum = $sum + moved.x + moved.y + moved.z
		$j = $j + 1
	}
	{
		locals: $locals,
		worlds: $worlds,
		sum: $sum,
	}
}

## The size at `place` among the run's arguments, at least 1.
size_given : List(Str), U64 -> U64
size_given = |arguments, place|
	match arguments.get(place) {
		Ok(word) =>
			match U64.from_str(word) {
				Ok(given) if given >= 1 => given
				_ => crash "usage: rocco ROUNDS NODES POINTS, each at least 1"
			}
		Err(_) => crash "usage: rocco ROUNDS NODES POINTS, each at least 1"
	}

main! = |arguments| {
	rounds = size_given(arguments, 0)
	nodes = size_given(arguments, 1)
	points = size_given(arguments, 2)
	made = scene(nodes, points)
	var $locals = made.locals
	var $worlds = made.locals
	var $sum = 0.0
	var $r = 0
	while $r < rounds {
		framed = frame(
			{
				locals: $locals,
				worlds: $worlds,
			},
			{ given: made, nodes, points },
		)
		$locals = framed.locals
		$worlds = framed.worlds
		$sum = $sum + framed.sum
		$r = $r + 1
	}
	# Truncated toward zero, as kava's truncate_to_i64: far below 2^53 here.
	checksum = ($sum * 1000000.0).to_i64_wrap()
	echo!("${checksum.to_str()}\n")
	Ok({})
}
