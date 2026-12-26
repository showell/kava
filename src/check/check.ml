module Local : sig
  type t

  val first : t
  val next : t -> t
  val index : t -> int
end = struct
  type t = int

  let first = 0
  let next local = local + 1
  let index local = local
end

module Func : sig
  type t

  val first : t
  val next : t -> t
  val index : t -> int
end = struct
  type t = int

  let first = 0
  let next func = func + 1
  let index func = func
end

type operand = Constant of Int64.t | Read of Local.t | Call of { func : Func.t; argument : expr }
and sum = Operand of operand | Add of sum * operand | Subtract of sum * operand
and expr = Sum of sum | Choose of { condition : comparison; chosen : expr; otherwise : expr }
and comparison = Less of sum * sum

type statement = Bind of { local : Local.t; init : expr } | Print_line of expr
type func = { returns : expr }
type checked = { functions : func list; main : statement list }
type trap = I64_overflow | Call_too_deep

let traps = [ I64_overflow; Call_too_deep ]

let trap_text = function
  | I64_overflow -> "kava: i64 overflow\n"
  | Call_too_deep -> "kava: call stack too deep\n"

let trap_status = function I64_overflow | Call_too_deep -> 1
let depth_limit = 1000
let parameter = Local.first

type refusal =
  | Unknown_name of Parse.name
  | Bound_twice of Parse.name
  | Unknown_function of Parse.name
  | Not_a_value of Parse.name
  | No_value of Parse.name
  | Value_dropped of Parse.name
  | Nothing_runs

let main_locals { main; _ } =
  List.fold_left
    (fun count statement -> match statement with Bind _ -> count + 1 | Print_line _ -> count)
    0 main

let function_locals { returns = _ } = Local.index parameter + 1

type binding = Bound_local of Local.t | Bound_function of Func.t | Bound_print_line

let ( let* ) = Result.bind
let lookup scope name = List.assoc_opt name.Parse.spelling scope

let rec operand scope = function
  | Parse.Integer n -> Ok (Constant n)
  | Parse.Variable name -> (
      match lookup scope name with
      | Some (Bound_local local) -> Ok (Read local)
      | Some (Bound_function _ | Bound_print_line) -> Error (Not_a_value name)
      | None -> Error (Unknown_name name))
  | Parse.Call { callee; argument } -> (
      match lookup scope callee with
      | Some (Bound_function func) ->
          let* argument = expr scope argument in
          Ok (Call { func; argument })
      | Some Bound_print_line -> Error (No_value callee)
      | Some (Bound_local _) | None -> Error (Unknown_function callee))

and sum scope = function
  | Parse.Operand o ->
      let* o = operand scope o in
      Ok (Operand o)
  | Parse.Add (left, right) ->
      let* left = sum scope left in
      let* right = operand scope right in
      Ok (Add (left, right))
  | Parse.Subtract (left, right) ->
      let* left = sum scope left in
      let* right = operand scope right in
      Ok (Subtract (left, right))

and expr scope = function
  | Parse.Sum s ->
      let* s = sum scope s in
      Ok (Sum s)
  | Parse.Choose { condition = Parse.Less (left, right); chosen; otherwise } ->
      let* left = sum scope left in
      let* right = sum scope right in
      let* chosen = expr scope chosen in
      let* otherwise = expr scope otherwise in
      Ok (Choose { condition = Less (left, right); chosen; otherwise })

let callable (_, binding) =
  match binding with Bound_function _ | Bound_print_line -> true | Bound_local _ -> false

let run program =
  let rec go scope local func functions main = function
    | [] ->
        if main = [] then Error Nothing_runs
        else Ok { functions = List.rev functions; main = List.rev main }
    | Parse.Let { bound; init } :: rest ->
        if Option.is_some (lookup scope bound) then Error (Bound_twice bound)
        else
          let* init = expr scope init in
          go
            ((bound.Parse.spelling, Bound_local local) :: scope)
            (Local.next local) func functions
            (Bind { local; init } :: main)
            rest
    | Parse.Function { named; parameter = bound; returns } :: rest ->
        if Option.is_some (lookup scope named) then Error (Bound_twice named)
        else
          let scope = (named.Parse.spelling, Bound_function func) :: scope in
          let visible = List.filter callable scope in
          if Option.is_some (lookup visible bound) then Error (Bound_twice bound)
          else
            let* returns = expr ((bound.Parse.spelling, Bound_local parameter) :: visible) returns in
            go scope local (Func.next func) ({ returns } :: functions) main rest
    | Parse.Invoke { callee; argument } :: rest -> (
        match lookup scope callee with
        | Some Bound_print_line ->
            let* argument = expr scope argument in
            go scope local func functions (Print_line argument :: main) rest
        | Some (Bound_function _) -> Error (Value_dropped callee)
        | Some (Bound_local _) | None -> Error (Unknown_function callee))
  in
  go [ ("print_line", Bound_print_line) ] Local.first Func.first [] [] program
