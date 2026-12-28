type integer = U8 | U32 | I32 | U64 | I64

type signedness = Signed | Unsigned

val signedness : integer -> signedness
val signednesses : signedness list
val integers : integer list
val listed : ('a -> 'a option) -> 'a -> 'a list

type integer_valued = Integer_valued
type f64_valued = F64_valued
type _ scalar = Integer_scalar : integer -> integer_valued scalar | F64_scalar : f64_valued scalar
type some_scalar = Some_scalar : 'k scalar -> some_scalar
module Frame_slot : sig
  type t

  val index : t -> int
end

module Local : sig
  type 'k t

  val frame_slot : 'k t -> Frame_slot.t
end

module Global : sig
  type 'k t

  val index : 'k t -> int
end

module Array_local : sig
  type 'k t

  val frame_slot : 'k t -> Frame_slot.t
end

module Array_global : sig
  type 'k t

  val index : 'k t -> int
end

type parameter = Scalar_parameter : 'k Local.t -> parameter | Array_parameter : 'k Array_local.t -> parameter

module Func : sig
  type 'gives t

  val index : 'gives t -> int
end

module U8 : sig
  type t
end

module U32 : sig
  type t
end

module U64 : sig
  type t
end

type value =
  | U8_value of U8.t
  | U32_value of U32.t
  | I32_value of Int32.t
  | U64_value of U64.t
  | I64_value of Int64.t

val largest : integer -> value
val least : integer -> value
val value_bits : value -> Int64.t

module F64 : sig
  type t

  val bits : t -> Int64.t
end

val limbs_of_any_f64 : int
val f64_text : Int64.t -> string

type 'k held = Local_held of 'k Array_local.t | Global_held of 'k Array_global.t
type some_held = Some_held : 'k held -> some_held

val held_scalar : 'k held -> 'k scalar
val same_array : some_held -> some_held -> bool

module Proof : sig
  type 'k t

  val counter : 'k t -> integer_valued Local.t
  val held : 'k t -> 'k held
end

module Guard : sig
  type t
end

type _ operator =
  | Add : 'k operator
  | Subtract : 'k operator
  | Multiply : 'k operator
  | Divide : 'k operator
  | Remainder : integer_valued operator

type relation = Less | Less_equal | Greater | Greater_equal | Equal | Not_equal

val relations : relation list

type rounding = Ties_to_even | Toward_zero

val roundings : rounding list

type position = { line : int; column : int }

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
  | Chosen : { condition : comparison; chosen : 'k expr; otherwise : 'k expr } -> 'k operand
and argument =
  | Scalar_argument : { parameter : 'k Local.t; value : 'k expr } -> argument
  | Array_argument : { parameter : 'k Array_local.t; array : 'k array_expr } -> argument
and _ array_expr =
  | Held : 'k held -> 'k array_expr
  | Choose_held : { condition : comparison; chosen : 'k array_expr; otherwise : 'k array_expr } -> 'k array_expr
and _ arithmetic =
  | Operand : 'k operand -> 'k arithmetic
  | Binary : 'k operator * 'k arithmetic * 'k arithmetic -> 'k arithmetic
and _ expr =
  | Arithmetic : 'k arithmetic -> 'k expr
  | Choose : { condition : comparison; chosen : 'k expr; otherwise : 'k expr } -> 'k expr
and comparison = Compare : relation * 'k arithmetic * 'k arithmetic -> comparison

type nothing = |

val never : nothing -> 'a

type store = Store : { local : 'k Local.t; init : 'k expr } -> store
type body_lengths = Some_length_may_change | Every_length_fixed of some_held list
type lengths = Lengths_of_its_body of body_lengths | Lengths_fixed_outside
type guard = Unguarded | Guarded_by of Guard.t

type ending = Newline | Same_line

val endings : ending list

type 'returns step =
  | Print : { ending : ending; value : 'k expr } -> 'returns step
  | Draw_line : { x1 : f64_valued expr; y1 : f64_valued expr; x2 : f64_valued expr; y2 : f64_valued expr } -> 'returns step
  | Assign : { local : 'k Local.t; value : 'k expr } -> 'returns step
  | Assign_index : { held : 'k held; index : integer_valued arithmetic; value : 'k expr } -> 'returns step
  | Assign_proved : { proof : 'k Proof.t; value : 'k expr } -> 'returns step
  | Push : { held : 'k held; value : 'k expr } -> 'returns step
  | Expect : { at : position; relation : relation; actual : 'k arithmetic; expected : 'k arithmetic } -> 'returns step
  | If : { condition : comparison; chosen : 'returns statement list; otherwise : 'returns statement list } -> 'returns step
  | Run : { func : unit Func.t; arguments : argument list } -> 'returns step
  | Return : 'returns -> 'returns step
  | Loop : 'returns loop -> 'returns step
and 'returns looped = Bind_each of store | Each of 'returns step
and 'returns loop =
  | While of { condition : comparison; body : 'returns looped list }
  | Range of {
      counter : integer_valued Local.t;
      limit : integer_valued Local.t;
      lo : integer_valued arithmetic;
      hi : integer_valued arithmetic;
      body : 'returns looped list;
      lengths : lengths;
      guard : guard;
    }
and 'returns statement = Bind of store | Step of 'returns step

type piece = Text of string | Got | Expected

type 'returns range_loop = { set_counter : store; set_limit : store; condition : comparison; body : 'returns looped list }

type 'k valued_body =
  | Valued_returns_anywhere of 'k expr statement list
  | Valued_returns_at_end of { statements : nothing statement list; gives : 'k expr }

type void_body = Void_returns_anywhere of unit statement list | Void_returns_at_end of nothing statement list

type func =
  | Valued : { id : 'k scalar Func.t; body : 'k valued_body } -> func
  | Void : { id : unit Func.t; body : void_body } -> func
type top =
  | Set_global : { global : 'k Global.t; init : 'k expr } -> top
  | Set_array_global : { global : 'k Array_global.t; elements : 'k expr list } -> top
  | Statement : nothing statement -> top
type checked = { functions : func list; main : top list }
type trap = Overflow of integer | Division_by_zero | Call_too_deep | Index_out_of_bounds | Out_of_memory | No_i64

val traps : trap list
val trap_text : trap -> string
val trap_status : trap -> int
val failure_status : int
val expect_message : position -> relation -> piece list
val depth_limit : int
val arithmetic_scalar : 'k arithmetic -> 'k scalar
val expr_scalar : 'k expr -> 'k scalar
val as_constant : 'k expr -> Int64.t option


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
  | Unreachable of Parse.position
  | Return_outside_function of Parse.position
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

val line_start : string
val line_between : string
val texts : checked -> string list
val main_locals : checked -> int
val main_most_indexed : checked -> int
val main_globals : checked -> int
val main_arrays : checked -> (some_scalar * int) list
val function_index : func -> int
val function_parameters : func -> parameter list
val function_locals : func -> int
val function_most_indexed : func -> int
val function_body_lengths : func -> body_lengths
type parsed = { library : Parse.program; program : Parse.program }
type library_refusal = Library_statement of Parse.position | Library_item of refusal
type refused = Program_refused of refusal | Library_refused of library_refusal

val library_refusal_text : library_refusal -> string

val run : parsed -> (checked, refused) result

module Inlined : sig
  type t

  val program : t -> checked
end

val inlined : checked -> Inlined.t
val guarded_loop : limit:integer_valued Local.t -> Guard.t -> 'returns looped list -> comparison * 'returns looped list

val range_loop :
  counter:integer_valued Local.t ->
  limit:integer_valued Local.t ->
  lo:integer_valued arithmetic ->
  hi:integer_valued arithmetic ->
  'returns looped list ->
  'returns range_loop
