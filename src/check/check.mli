module Local : sig
  type t

  val index : t -> int
end

module Func : sig
  type t

  val index : t -> int
end

type operand = Constant of Int64.t | Read of Local.t | Call of { func : Func.t; argument : expr }
and sum = Operand of operand | Add of sum * operand | Subtract of sum * operand
and expr = Sum of sum | Choose of { condition : comparison; chosen : expr; otherwise : expr }
and comparison = Less of sum * sum

type step = Print_line of expr | Assign of { local : Local.t; value : expr }

type statement =
  | Bind of { local : Local.t; init : expr }
  | Step of step
  | While of { condition : comparison; body : step list }

type func = { returns : expr }
type checked = { functions : func list; main : statement list }
type trap = I64_overflow | Call_too_deep

val traps : trap list
val trap_text : trap -> string
val trap_status : trap -> int
val depth_limit : int
val parameter : Local.t

type refusal =
  | Unknown_name of Parse.name
  | Bound_twice of Parse.name
  | Unknown_function of Parse.name
  | Not_a_value of Parse.name
  | No_value of Parse.name
  | Value_dropped of Parse.name
  | Nothing_runs
  | Not_assignable of Parse.name

val main_locals : checked -> int
val function_locals : func -> int
val run : Parse.program -> (checked, refusal) result
