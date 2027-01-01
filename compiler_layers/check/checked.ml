open Vocabulary

module Frame_slot : sig
  type t

  val make : int -> t
  val index : t -> int
end = struct
  type t = int

  let make index = index
  let index slot = slot
end

type binding = Const | Let

module Local : sig
  type 'k t

  val make : int -> 'k scalar -> binding -> 'k t
  val frame_slot : 'k t -> Frame_slot.t
  val scalar : 'k t -> 'k scalar
  val binding : 'k t -> binding
  val same : 'a t -> 'b t -> ('a, 'b) same option
end = struct
  type 'k t = { frame_slot : Frame_slot.t; scalar : 'k scalar; binding : binding; witness : 'k Witness.t }

  let make index scalar binding = { frame_slot = Frame_slot.make index; scalar; binding; witness = Witness.fresh () }
  let frame_slot { frame_slot; scalar = _; binding = _; witness = _ } = frame_slot
  let scalar { frame_slot = _; scalar; binding = _; witness = _ } = scalar
  let binding { frame_slot = _; scalar = _; binding; witness = _ } = binding
  let same { frame_slot = _; scalar = _; binding = _; witness = a } { frame_slot = _; scalar = _; binding = _; witness = b } = Witness.same a b
end

module Let_local : sig
  type 'k t

  val of_local : 'k Local.t -> 'k t option
  val local : 'k t -> 'k Local.t
  val renamed : ('k Local.t -> 'k Local.t) -> 'k t -> 'k t
end = struct
  type 'k t = 'k Local.t

  let of_local local = match Local.binding local with Let -> Some local | Const -> None
  let local found = found
  let renamed rename found = rename found
end

module Array_local : sig
  type 'k t

  val make : int -> 'k scalar -> 'k t
  val frame_slot : 'k t -> Frame_slot.t
  val scalar : 'k t -> 'k scalar
  val same : 'a t -> 'b t -> ('a, 'b) same option
end = struct
  type 'k t = { frame_slot : Frame_slot.t; scalar : 'k scalar; witness : 'k Witness.t }

  let make index scalar = { frame_slot = Frame_slot.make index; scalar; witness = Witness.fresh () }
  let frame_slot { frame_slot; scalar = _; witness = _ } = frame_slot
  let scalar { frame_slot = _; scalar; witness = _ } = scalar
  let same { frame_slot = _; scalar = _; witness = a } { frame_slot = _; scalar = _; witness = b } = Witness.same a b
end

type parameter = Scalar_parameter : 'k Local.t -> parameter | Array_parameter : 'k Array_local.t -> parameter

let parameter_of index = function
  | Parse.Scalar_typed annotation -> (
      match scalar_of annotation with Some_scalar scalar -> Scalar_parameter (Local.make index scalar Const))
  | Parse.Array_typed annotation -> (
      match scalar_of annotation with Some_scalar scalar -> Array_parameter (Array_local.make index scalar))

module Func : sig
  type 'gives t

  val make : int -> Parse.typed list -> 'gives -> 'gives t
  val index : 'gives t -> int
  val parameters : 'gives t -> parameter list
  val gives : 'gives t -> 'gives
  val same : 'a t -> 'b t -> ('a, 'b) same option
end = struct
  type 'gives t = { index : int; parameters : parameter list; gives : 'gives; witness : 'gives Witness.t }

  let make index takes gives = { index; parameters = List.mapi parameter_of takes; gives; witness = Witness.fresh () }
  let index { index; parameters = _; gives = _; witness = _ } = index
  let parameters { index = _; parameters; gives = _; witness = _ } = parameters
  let gives { index = _; parameters = _; gives; witness = _ } = gives
  let same { index = _; parameters = _; gives = _; witness = a } { index = _; parameters = _; gives = _; witness = b } = Witness.same a b
end

module Global : sig
  type 'k t

  val make : int -> 'k scalar -> 'k t
  val index : 'k t -> int
  val scalar : 'k t -> 'k scalar
end = struct
  type 'k t = { index : int; scalar : 'k scalar }

  let make index scalar = { index; scalar }
  let index { index; scalar = _ } = index
  let scalar { index = _; scalar } = scalar
end

module Array_global : sig
  type 'k t

  val make : int -> 'k scalar -> 'k t
  val index : 'k t -> int
  val scalar : 'k t -> 'k scalar
  val same : 'a t -> 'b t -> ('a, 'b) same option
end = struct
  type 'k t = { index : int; scalar : 'k scalar; witness : 'k Witness.t }

  let make index scalar = { index; scalar; witness = Witness.fresh () }
  let index { index; scalar = _; witness = _ } = index
  let scalar { index = _; scalar; witness = _ } = scalar
  let same { index = _; scalar = _; witness = a } { index = _; scalar = _; witness = b } = Witness.same a b
end

type 'k held = Local_held of 'k Array_local.t | Global_held of 'k Array_global.t
type some_held = Some_held : 'k held -> some_held

let held_scalar = function
  | Local_held local -> Array_local.scalar local
  | Global_held global -> Array_global.scalar global

let array_local_slot local = Frame_slot.index (Array_local.frame_slot local)
let local_slot local = Frame_slot.index (Local.frame_slot local)

type array_identity = Global_array_identity of int | Parameter_identity of int

let identity : type k. k held -> array_identity = function
  | Local_held local -> Parameter_identity (array_local_slot local)
  | Global_held global -> Global_array_identity (Array_global.index global)

let same_held : type a b. a held -> b held -> (a, b) same option =
 fun found want ->
  match (found, want) with
  | Local_held f, Local_held w -> Array_local.same f w
  | Global_held f, Global_held w -> Array_global.same f w
  | Local_held _, Global_held _ | Global_held _, Local_held _ -> None

let same_array found want =
  match (found, want) with Some_held f, Some_held w -> Option.is_some (same_held f w)

module Proof : sig
  type 'k t

  val make : integer_valued Local.t -> 'k held -> 'k t
  val counter : 'k t -> integer_valued Local.t
  val held : 'k t -> 'k held
end = struct
  type 'k t = { counter : integer_valued Local.t; held : 'k held }

  let make counter held = { counter; held }
  let counter { counter; held = _ } = counter
  let held { counter = _; held } = held
end

module Guard : sig
  type t

  val make : 'k Proof.t -> some_held -> t
  val counter : t -> integer_valued Local.t
  val held : t -> some_held
end = struct
  type t = { counter : integer_valued Local.t; held : some_held }

  let make proof held = { counter = Proof.counter proof; held }
  let counter { counter; held = _ } = counter
  let held { counter = _; held } = held
end

type _ operand =
  | Constant : value -> integer_valued operand
  | F64_constant : F64.t -> f64_valued operand
  | Read : 'k Local.t -> 'k operand
  | Read_global : 'k Global.t -> 'k operand
  | Call : { func : 'k scalar Func.t; arguments : argument list } -> 'k operand
  | Index : { held : 'k held; index : integer_valued arithmetic } -> 'k operand
  | Index_proved : 'k Proof.t -> 'k operand
  | Length : 'h held -> integer_valued operand
  | Sqrt : f64_valued expr -> f64_valued operand
  | To_f64 : integer_valued expr -> f64_valued operand
  | Widened : { argument : integer_valued expr; wider : integer } -> integer_valued operand
  | Rounded_to_i64 : { argument : f64_valued expr; rounding : rounding } -> integer_valued operand
  | Negate : 'k arithmetic -> 'k operand
  | Chosen : { condition : condition; chosen : 'k expr; otherwise : 'k expr } -> 'k operand
and argument =
  | Scalar_argument : { parameter : 'k Local.t; value : 'k expr } -> argument
  | Array_argument : { parameter : 'k Array_local.t; array : 'k array_expr } -> argument
and _ array_expr =
  | Held : 'k held -> 'k array_expr
  | Choose_held : { condition : condition; chosen : 'k array_expr; otherwise : 'k array_expr } -> 'k array_expr
and _ arithmetic =
  | Operand : 'k operand -> 'k arithmetic
  | Binary : 'k operator * 'k arithmetic * 'k arithmetic -> 'k arithmetic
and _ expr =
  | Arithmetic : 'k arithmetic -> 'k expr
  | Choose : { condition : condition; chosen : 'k expr; otherwise : 'k expr } -> 'k expr
and comparison = Compare : relation * 'k arithmetic * 'k arithmetic -> comparison
and condition = Compared of comparison | And of condition * condition | Or of condition * condition | Not of condition

type store = Store : { local : 'k Local.t; init : 'k expr } -> store
type body_lengths = Some_length_may_change | Every_length_fixed of some_held list
type lengths = Lengths_of_its_body of body_lengths | Lengths_fixed_outside
type guard = Unguarded | Guarded_by of Guard.t

type ('returns, 'jumps) step =
  | Print : { ending : ending; value : 'k expr } -> ('returns, 'jumps) step
  | Draw_line : { x1 : f64_valued expr; y1 : f64_valued expr; x2 : f64_valued expr; y2 : f64_valued expr } -> ('returns, 'jumps) step
  | Assign : { local : 'k Let_local.t; value : 'k expr } -> ('returns, 'jumps) step
  | Assign_index : { held : 'k held; index : integer_valued arithmetic; value : 'k expr } -> ('returns, 'jumps) step
  | Assign_proved : { proof : 'k Proof.t; value : 'k expr } -> ('returns, 'jumps) step
  | Push : { held : 'k held; value : 'k expr } -> ('returns, 'jumps) step
  | Expect : { at : position; relation : relation; actual : 'k arithmetic; expected : 'k arithmetic } -> ('returns, 'jumps) step
  | If : { condition : condition; chosen : ('returns, 'jumps) statement list; otherwise : ('returns, 'jumps) statement list } -> ('returns, 'jumps) step
  | Run : { func : unit Func.t; arguments : argument list } -> ('returns, 'jumps) step
  | Return : 'returns -> ('returns, 'jumps) step
  | Loop : 'returns loop -> ('returns, 'jumps) step
  | Loop_jump : 'jumps -> ('returns, 'jumps) step
and ('returns, 'jumps) looped = Bind_each of store | Each of ('returns, 'jumps) step
and 'returns loop =
  | While of { condition : condition; body : ('returns, jump) looped list }
  | Range of {
      counter : integer_valued Local.t;
      limit : integer_valued Local.t;
      lo : integer_valued arithmetic;
      hi : integer_valued arithmetic;
      body : ('returns, jump) looped list;
      lengths : lengths;
      guard : guard;
    }
and ('returns, 'jumps) statement = Bind of store | Step of ('returns, 'jumps) step

type counter_step = { counter : integer_valued Local.t; next : integer_valued expr }
type 'returns range_loop = { set_counter : store; set_limit : store; condition : comparison; body : ('returns, jump) looped list; step : counter_step }

type 'r returning_block = { earlier : ('r, nothing) statement list; last : 'r block_end }
and 'r block_end = Ends_with_return of 'r | Ends_with_if of { condition : condition; chosen : 'r returning_block; otherwise : 'r returning_block }

type 'k valued_body =
  | Valued_returns_anywhere of 'k expr returning_block
  | Valued_returns_at_end of { statements : (nothing, nothing) statement list; gives : 'k expr }

type void_body = Void_returns_anywhere of (unit, nothing) statement list | Void_returns_at_end of (nothing, nothing) statement list

type func =
  | Valued : { id : 'k scalar Func.t; body : 'k valued_body } -> func
  | Void : { id : unit Func.t; body : void_body } -> func
type top =
  | Set_global : { global : 'k Global.t; init : 'k expr } -> top
  | Set_array_global : { global : 'k Array_global.t; elements : 'k expr list } -> top
  | Statement : (nothing, nothing) statement -> top
type checked = { functions : func list; main : top list }

let rec returning_statements { earlier; last } = earlier @ [ Step (step_of_ending last) ]

and step_of_ending = function
  | Ends_with_return value -> Return value
  | Ends_with_if { condition; chosen; otherwise } -> If { condition; chosen = returning_statements chosen; otherwise = returning_statements otherwise }

let rec operand_scalar : type k. k operand -> k scalar = function
  | Constant value -> Integer_scalar (value_integer value)
  | F64_constant _ -> F64_scalar
  | Sqrt _ -> F64_scalar
  | To_f64 _ -> F64_scalar
  | Widened { argument = _; wider } -> Integer_scalar wider
  | Rounded_to_i64 _ -> i64_scalar
  | Negate a -> arithmetic_scalar a
  | Read local -> Local.scalar local
  | Read_global global -> Global.scalar global
  | Call { func; arguments = _ } -> Func.gives func
  | Index { held; index = _ } -> held_scalar held
  | Index_proved proof -> held_scalar (Proof.held proof)
  | Length _ -> i64_scalar
  | Chosen { condition = _; chosen; otherwise = _ } -> expr_scalar chosen

and arithmetic_scalar : type k. k arithmetic -> k scalar = function
  | Operand o -> operand_scalar o
  | Binary (_, left, _) -> arithmetic_scalar left

and expr_scalar : type k. k expr -> k scalar = function
  | Arithmetic s -> arithmetic_scalar s
  | Choose { condition = _; chosen; otherwise = _ } -> expr_scalar chosen

let as_literal : type k. k expr -> k operand option = function
  | Choose _ | Arithmetic (Binary _) -> None
  | Arithmetic (Operand o) -> (
      match o with
      | Constant _ | F64_constant _ -> Some o
      | Read _ | Read_global _ | Call _ | Index _ | Index_proved _ | Length _ | Sqrt _ | To_f64 _ | Widened _ | Rounded_to_i64 _ | Negate _ | Chosen _ -> None)

let rec step_binds : type r j. (r, j) step -> int = function
  | If { condition = _; chosen; otherwise } -> binds chosen + binds otherwise
  | Loop (While { condition = _; body }) -> looped_binds body
  | Loop (Range { counter = _; limit = _; lo = _; hi = _; body; lengths = _; guard = _ }) -> 2 + looped_binds body
  | Print _ | Draw_line _ | Assign _ | Assign_index _ | Assign_proved _ | Push _ | Expect _ | Run _ | Return _ | Loop_jump _ -> 0

and looped_binds : type r j. (r, j) looped list -> int =
 fun body -> List.fold_left (fun count item -> match item with Bind_each _ -> count + 1 | Each s -> count + step_binds s) 0 body

and statement_binds : type r j. (r, j) statement -> int = function Bind _ -> 1 | Step s -> step_binds s

and binds : type r j. (r, j) statement list -> int = fun statements -> List.fold_left (fun count statement -> count + statement_binds statement) 0 statements

let main_statements main = List.filter_map (function Statement s -> Some s | Set_global _ | Set_array_global _ -> None) main

let main_locals { main; functions = _ } = binds (main_statements main)

let indexed_count = function
  | Lengths_of_its_body (Every_length_fixed held) -> List.length held
  | Lengths_of_its_body Some_length_may_change | Lengths_fixed_outside -> 0

let rec step_most_indexed : type r j. (r, j) step -> int = function
  | If { condition = _; chosen; otherwise } -> max (most_indexed chosen) (most_indexed otherwise)
  | Loop (While { condition = _; body }) -> looped_most_indexed body
  | Loop (Range { counter = _; limit = _; lo = _; hi = _; body; lengths; guard = _ }) -> max (indexed_count lengths) (looped_most_indexed body)
  | Print _ | Draw_line _ | Assign _ | Assign_index _ | Assign_proved _ | Push _ | Expect _ | Run _ | Return _ | Loop_jump _ -> 0

and looped_most_indexed : type r j. (r, j) looped list -> int =
 fun body -> List.fold_left (fun most item -> match item with Bind_each _ -> most | Each s -> max most (step_most_indexed s)) 0 body

and most_indexed : type r j. (r, j) statement list -> int =
 fun statements -> List.fold_left (fun most statement -> match statement with Step s -> max most (step_most_indexed s) | Bind _ -> most) 0 statements

let main_most_indexed { main; functions = _ } = most_indexed (main_statements main)

let main_globals { main; functions = _ } =
  List.fold_left (fun count top -> match top with Set_global _ -> count + 1 | Set_array_global _ | Statement _ -> count) 0 main

let main_arrays { main; functions = _ } =
  List.filter_map
    (function
      | Set_array_global { global; elements } -> Some (Some_scalar (Array_global.scalar global), List.length elements)
      | Set_global _ | Statement _ -> None)
    main

let function_index = function
  | Valued { id; body = _ } -> Func.index id
  | Void { id; body = _ } -> Func.index id

let function_parameters = function
  | Valued { id; body = _ } -> Func.parameters id
  | Void { id; body = _ } -> Func.parameters id

let function_locals = function
  | Valued { id; body = Valued_returns_anywhere block } -> List.length (Func.parameters id) + binds (returning_statements block)
  | Valued { id; body = Valued_returns_at_end { statements; gives = _ } } -> List.length (Func.parameters id) + binds statements
  | Void { id; body = Void_returns_anywhere statements } -> List.length (Func.parameters id) + binds statements
  | Void { id; body = Void_returns_at_end statements } -> List.length (Func.parameters id) + binds statements

let function_most_indexed = function
  | Valued { id = _; body = Valued_returns_anywhere block } -> most_indexed (returning_statements block)
  | Valued { id = _; body = Valued_returns_at_end { statements; gives = _ } } -> most_indexed statements
  | Void { id = _; body = Void_returns_anywhere statements } -> most_indexed statements
  | Void { id = _; body = Void_returns_at_end statements } -> most_indexed statements

type counter = Unproved of integer_valued Local.t | Proved : 'k Proof.t -> counter

let counter_local = function Unproved local -> local | Proved proof -> Proof.counter proof

type some_local = Some_local : 'k Local.t -> some_local
type touch = Changes_length | Indexes of some_held

let rec returning_block_of statements =
  match List.rev statements with
  | Step (Return value) :: earlier -> Some { earlier = List.rev earlier; last = Ends_with_return value }
  | Step (If { condition; chosen; otherwise }) :: earlier -> (
      match (returning_block_of chosen, returning_block_of otherwise) with
      | Some chosen, Some otherwise -> Some { earlier = List.rev earlier; last = Ends_with_if { condition; chosen; otherwise } }
      | None, _ | _, None -> None)
  | Step (Print _ | Draw_line _ | Assign _ | Assign_index _ | Assign_proved _ | Push _ | Expect _ | Run _ | Loop _) :: _ | Bind _ :: _ | [] -> None
  | Step (Loop_jump _) :: _ -> .

let looped_of = function Bind store -> Bind_each store | Step s -> Each s
let statement_of = function Bind_each store -> Bind store | Each s -> Step s
