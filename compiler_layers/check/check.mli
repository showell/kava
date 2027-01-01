open Vocabulary

module Frame_slot : sig
  type t

  val index : t -> int
end

type binding = Const | Let

module Local : sig
  type 'k t

  val frame_slot : 'k t -> Frame_slot.t
  val scalar : 'k t -> 'k scalar
  val same : 'a t -> 'b t -> ('a, 'b) same option
end

module Let_local : sig
  type 'k t

  val of_local : 'k Local.t -> 'k t option
  val local : 'k t -> 'k Local.t
end

module Global : sig
  type 'k t

  val index : 'k t -> int
  val scalar : 'k t -> 'k scalar
end

module Array_local : sig
  type 'k t

  val frame_slot : 'k t -> Frame_slot.t
  val same : 'a t -> 'b t -> ('a, 'b) same option
end

module Array_global : sig
  type 'k t

  val index : 'k t -> int
end

type parameter = Scalar_parameter : 'k Local.t -> parameter | Array_parameter : 'k Array_local.t -> parameter

module Func : sig
  type 'gives t

  val index : 'gives t -> int
  val gives : 'gives t -> 'gives
end

type 'k held = Local_held of 'k Array_local.t | Global_held of 'k Array_global.t
type some_held = Some_held : 'k held -> some_held

val held_scalar : 'k held -> 'k scalar
val same_held : 'a held -> 'b held -> ('a, 'b) same option
val same_array : some_held -> some_held -> bool

type array_identity = Global_array_identity of int | Parameter_identity of int

val identity : 'k held -> array_identity

module Proof : sig
  type 'k t

  val counter : 'k t -> integer_valued Local.t
  val held : 'k t -> 'k held
end

module Guard : sig
  type t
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

val returning_statements : 'r returning_block -> ('r, nothing) statement list
val arithmetic_scalar : 'k arithmetic -> 'k scalar
val expr_scalar : 'k expr -> 'k scalar

type exit = Returned | Jumped of Parse.jump | Branched

type refusal =
  | Unknown_name of Parse.name
  | Bound_twice of Parse.name
  | Unknown_function of Parse.name
  | Not_a_value of Parse.name
  | No_value of Parse.name
  | Value_dropped of Parse.name
  | Nothing_runs
  | Not_assignable of Parse.name
  | Never_assigned of Parse.name
  | Type_mismatch of { at : Parse.name; wanted : some_scalar; found : some_scalar }
  | Literal_too_large of { at : Parse.position; integer : integer }
  | Literal_too_small of { at : Parse.position; integer : integer }
  | Unsigned_negation of { at : Parse.position; integer : integer }
  | Untyped_literal of Parse.position
  | Zero_divisor of Parse.position
  | Argument_count of { at : Parse.name; wanted : int; found : int }
  | Nested_function of Parse.name
  | Missing_return of Parse.name
  | Unreachable of { exit : exit; at : Parse.position }
  | Return_outside_function of Parse.position
  | Jump_outside_loop of { jump : Parse.jump; at : Parse.position }
  | Return_without_value of Parse.position
  | Return_value_in_void of Parse.position
  | Array_where_scalar of { at : Parse.position; wanted : some_scalar }
  | Array_printed of { at : Parse.position; printer : Parse.name }
  | Scalar_where_array of { at : Parse.position; found : some_scalar }
  | F64_where_integer of { at : Parse.position; wanted : integer }
  | Integer_literal_where_f64 of Parse.position
  | No_conversion of { at : Parse.name; found : some_scalar }
  | F64_remainder of Parse.position
  | F64_bare_literal of Parse.position
  | Range_f64_bounds of Parse.position
  | Array_binding of Parse.name
  | Array_gives of { at : Parse.name; wanted : some_scalar; found : some_scalar }
  | Length_gives of { at : Parse.name; wanted : some_scalar }
  | Array_mismatch of { at : Parse.name; wanted : some_scalar; found : some_scalar }
  | Array_assigned of Parse.name

val refusal_text : refusal -> string

val main_locals : checked -> int
val main_most_indexed : checked -> int
val main_globals : checked -> int
val main_arrays : checked -> (some_scalar * int) list
val function_index : func -> int
val function_parameters : func -> parameter list
val function_body_lengths : func -> body_lengths

type fixed_length = private { global : int; length : int }

val fixed_lengths : checked -> fixed_length list
val function_locals : func -> int
val function_most_indexed : func -> int
type parsed = { library : Parse.program; program : Parse.program }
type library_refusal = Library_statement of Parse.position | Library_item of refusal
type refused = Program_refused of refusal | Library_refused of library_refusal

val library_refusal_text : library_refusal -> string

val run : parsed -> (checked, refused) result

module Inlined : sig
  type t

  val program : t -> checked
  val number : t -> 'g Func.t -> int
end

val inlined : checked -> Inlined.t
val guarded_loop : limit:integer_valued Local.t -> Guard.t -> ('returns, jump) looped list -> comparison * ('returns, jump) looped list

val range_loop :
  counter:integer_valued Local.t ->
  limit:integer_valued Local.t ->
  lo:integer_valued arithmetic ->
  hi:integer_valued arithmetic ->
  ('returns, jump) looped list ->
  'returns range_loop
