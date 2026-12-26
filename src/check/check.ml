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

type operand = Constant of Int64.t | Read of Local.t
type expr = Operand of operand | Add of expr * operand
type statement = Bind of { local : Local.t; init : expr } | Print_line of expr
type checked = statement list
type trap = I64_overflow

let trap_text = function I64_overflow -> "kava: i64 overflow\n"
let trap_status = function I64_overflow -> 1

type refusal =
  | Unknown_name of Parse.name
  | Bound_twice of Parse.name
  | Unknown_function of Parse.name

let local_count checked =
  List.fold_left
    (fun count statement ->
      match statement with Bind _ -> count + 1 | Print_line _ -> count)
    0 checked

let ( let* ) = Result.bind

let operand scope = function
  | Parse.Integer n -> Ok (Constant n)
  | Parse.Variable name -> (
      match List.assoc_opt name.Parse.spelling scope with
      | Some local -> Ok (Read local)
      | None -> Error (Unknown_name name))

let rec expr scope = function
  | Parse.Operand o ->
      let* o = operand scope o in
      Ok (Operand o)
  | Parse.Add (left, right) ->
      let* left = expr scope left in
      let* right = operand scope right in
      Ok (Add (left, right))

let run program =
  let rec go scope next acc = function
    | [] -> Ok (List.rev acc)
    | Parse.Let { bound; init } :: rest ->
        if List.mem_assoc bound.Parse.spelling scope then Error (Bound_twice bound)
        else
          let* init = expr scope init in
          go ((bound.Parse.spelling, next) :: scope) (Local.next next)
            (Bind { local = next; init } :: acc)
            rest
    | Parse.Call { callee; argument } :: rest ->
        if callee.Parse.spelling <> "print_line" then Error (Unknown_function callee)
        else
          let* argument = expr scope argument in
          go scope next (Print_line argument :: acc) rest
  in
  go [] Local.first [] program
