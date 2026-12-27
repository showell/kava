type integer = U8 | U32 | I32 | U64 | I64

val integer_text : integer -> string

type signedness = Signed | Unsigned

val signedness : integer -> signedness
val signednesses : signedness list
val integers : integer list
val listed : ('a -> 'a option) -> 'a -> 'a list

module Local : sig
  type t

  val index : t -> int
end

module Global : sig
  type t

  val index : t -> int
end

module Array_local : sig
  type t

  val index : t -> int
end

module Array_global : sig
  type t

  val index : t -> int
end

type parameter = Integer_parameter of Local.t | Array_parameter of Array_local.t

module Func : sig
  type 'gives t

  val index : 'gives t -> int
  val parameters : 'gives t -> parameter list
end

module U8 : sig
  type t

  val bits : t -> Int64.t
end

module U32 : sig
  type t

  val bits : t -> Int64.t
end

module U64 : sig
  type t

  val bits : t -> Int64.t
end

type value =
  | U8_value of U8.t
  | U32_value of U32.t
  | I32_value of Int32.t
  | U64_value of U64.t
  | I64_value of Int64.t

val largest : integer -> value
val least : integer -> value
val value_text : value -> string
val value_bits : value -> Int64.t
type operator = Add | Subtract | Multiply | Divide | Remainder
type relation = Less | Less_equal | Greater | Greater_equal | Equal | Not_equal

val relations : relation list
type position = { line : int; column : int }
type held = Local_held of Array_local.t | Global_held of Array_global.t

val held_integer : held -> integer

module Proof : sig
  type t

  val counter : t -> Local.t
  val held : t -> held
end

module Guard : sig
  type t
end

type operand =
  | Constant of value
  | Read of Local.t
  | Read_global of Global.t
  | Call of { func : integer Func.t; arguments : argument list }
  | Index of { held : held; index : arithmetic }
  | Index_proved of Proof.t
  | Length of held
and argument = Integer_argument of expr | Array_argument of array_expr
and array_expr = Held of held | Choose_held of { condition : comparison; chosen : array_expr; otherwise : array_expr }
and arithmetic = Operand of operand | Binary of operator * arithmetic * arithmetic
and expr = Arithmetic of arithmetic | Choose of { condition : comparison; chosen : expr; otherwise : expr }
and comparison = Compare of relation * arithmetic * arithmetic

type nothing = |

type ending = Newline | Same_line

val endings : ending list

type 'returns step =
  | Print of { ending : ending; value : expr }
  | Assign of { local : Local.t; value : expr }
  | Assign_index of { held : held; index : arithmetic; value : expr }
  | Assign_proved of { proof : Proof.t; value : expr }
  | Push of { held : held; value : expr }
  | Expect of { at : position; relation : relation; actual : arithmetic; expected : arithmetic }
  | If of { condition : comparison; chosen : 'returns step list; otherwise : 'returns step list }
  | Run of { func : unit Func.t; arguments : argument list }
  | Return of 'returns

type piece = Text of string | Got | Expected

type store = { local : Local.t; init : expr }
type 'returns looped = Bind_each of store | Each of 'returns step

type lengths = Lengths_may_change | Lengths_fixed of held list
type guard = Unguarded | Guarded_by of Guard.t

type 'returns statement =
  | Bind of store
  | Step of 'returns step
  | While of { condition : comparison; body : 'returns looped list }
  | Range of {
      counter : Local.t;
      limit : Local.t;
      lo : arithmetic;
      hi : arithmetic;
      body : 'returns looped list;
      lengths : lengths;
      guard : guard;
    }

type func =
  | Valued of { id : integer Func.t; body : expr statement list }
  | Void of { id : unit Func.t; body : unit statement list }
type top =
  | Set_global of { global : Global.t; init : expr }
  | Set_array_global of { global : Array_global.t; elements : expr list }
  | Statement of nothing statement
type checked = { functions : func list; main : top list }
type trap = Overflow of integer | Division_by_zero | Call_too_deep | Index_out_of_bounds | Out_of_memory

val traps : trap list
val trap_text : trap -> string
val trap_status : trap -> int
val failure_status : int
val expect_message : position -> relation -> piece list
val depth_limit : int
val arithmetic_integer : arithmetic -> integer
val expr_integer : expr -> integer
val as_constant : expr -> value option
val looped_returns : 'returns looped list -> bool

type kind = Integer_kind | Array_kind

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
  | Type_mismatch of { at : Parse.name; wanted : integer; found : integer }
  | Literal_too_large of { at : Parse.position; integer : integer }
  | Untyped_literal of Parse.position
  | Zero_divisor of Parse.position
  | Argument_count of { at : Parse.name; wanted : int; found : int }
  | Nested_function of Parse.name
  | Missing_return of Parse.name
  | Unreachable of Parse.position
  | Return_outside_function of Parse.position
  | Return_without_value of Parse.position
  | Return_value_in_void of Parse.position
  | Kind_mismatch of { at : Parse.position; wanted : kind }
  | Array_binding of Parse.name
  | Array_gives of { at : Parse.name; wanted : integer; found : integer }
  | Length_gives of { at : Parse.name; wanted : integer }
  | Array_mismatch of { at : Parse.name; wanted : integer; found : integer }
  | Array_assigned of Parse.name

val refusal_text : refusal -> string

val texts : checked -> string list
val main_locals : checked -> int
val main_most_indexed : checked -> int
val main_globals : checked -> int
val main_arrays : checked -> (integer * int) list
val function_index : func -> int
val function_parameters : func -> parameter list
val function_locals : func -> int
val function_most_indexed : func -> int
val run : Parse.program -> (checked, refusal) result
val guarded_loop : limit:Local.t -> Guard.t -> 'returns looped list -> comparison * 'returns looped list
