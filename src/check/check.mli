type integer = I32 | I64

val integer_text : integer -> string
val largest : integer -> Int64.t
val least : integer -> Int64.t

module Local : sig
  type t

  val index : t -> int
end

module Func : sig
  type t

  val index : t -> int
  val parameter : t -> Local.t
end

type value = I32_value of Int32.t | I64_value of Int64.t
type operator = Add | Subtract | Multiply | Divide | Remainder

type operand = Constant of value | Read of Local.t | Call of { func : Func.t; argument : expr }
and arithmetic = Operand of operand | Binary of operator * arithmetic * arithmetic
and expr = Arithmetic of arithmetic | Choose of { condition : comparison; chosen : expr; otherwise : expr }
and comparison = Less of arithmetic * arithmetic

type step = Print_line of expr | Assign of { local : Local.t; value : expr }

type statement =
  | Bind of { local : Local.t; init : expr }
  | Step of step
  | While of { condition : comparison; body : step list }

type func = { id : Func.t; returns : expr }
type checked = { functions : func list; main : statement list }
type trap = Overflow of integer | Division_by_zero | Call_too_deep

val traps : trap list
val trap_text : trap -> string
val trap_status : trap -> int
val depth_limit : int
val arithmetic_integer : arithmetic -> integer

type refusal =
  | Unknown_name of Parse.name
  | Bound_twice of Parse.name
  | Unknown_function of Parse.name
  | Not_a_value of Parse.name
  | No_value of Parse.name
  | Value_dropped of Parse.name
  | Nothing_runs
  | Not_assignable of Parse.name
  | Type_mismatch of { at : Parse.name; wanted : integer; found : integer }
  | Literal_too_large of { at : Parse.position; integer : integer }
  | Untyped_literal of Parse.position
  | Parameter_not_i64 of Parse.name
  | Return_not_i64 of Parse.name
  | Zero_divisor of Parse.position

val main_locals : checked -> int
val function_locals : func -> int
val run : Parse.program -> (checked, refusal) result
