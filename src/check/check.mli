module Local : sig
  type t

  val index : t -> int
end

type operand = Constant of Int64.t | Read of Local.t
type expr = Operand of operand | Add of expr * operand
type statement = Bind of { local : Local.t; init : expr } | Print_line of expr
type checked = statement list
type trap = I64_overflow

val trap_text : trap -> string
val trap_status : trap -> int

type refusal =
  | Unknown_name of Parse.name
  | Bound_twice of Parse.name
  | Unknown_function of Parse.name

val local_count : checked -> int
val run : Parse.program -> (checked, refusal) result
