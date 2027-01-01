open Vocabulary

include Checked
include Refusal

type bound =
  | Bound_local : 'k Local.t -> bound
  | Bound_counter : counter -> bound
  | Bound_global : 'k Global.t -> bound
  | Bound_array_global : 'k Array_global.t -> bound
  | Bound_array_parameter : 'k Array_local.t -> bound
  | Bound_function : 'k scalar Func.t -> bound
  | Bound_void : unit Func.t -> bound
  | Bound_print : ending -> bound
  | Bound_line : bound
  | Bound_builtin : builtin -> bound

and builtin = Takes_sqrt | Converts_to_f64 | Widens_to of integer | Rounds_to_i64 of rounding

let builtin_scalar = function
  | Takes_sqrt | Converts_to_f64 -> Some_scalar F64_scalar
  | Widens_to wider -> Some_scalar (Integer_scalar wider)
  | Rounds_to_i64 _ -> Some_scalar i64_scalar

type ('returns, 'k) returning = {
  value : (string * bound) list -> Parse.position -> Parse.expr -> ('returns, refusal) result;
  nothing : Parse.position -> ('returns, refusal) result;
  values : 'returns -> 'k expr list;
}

let ( let* ) = Result.bind
let lookup scope name = List.assoc_opt name.Parse.spelling scope

type typing = Typed of some_scalar | Literal | Not_scalar

let either_typing left right =
  match (left, right) with
  | Typed t, _ | _, Typed t -> Typed t
  | Not_scalar, (Literal | Not_scalar) | Literal, Not_scalar -> Not_scalar
  | Literal, Literal -> Literal

let rec operand_type scope = function
  | Parse.Integer _ -> Literal
  | Parse.F64_literal _ -> Typed (Some_scalar F64_scalar)
  | Parse.Negated { at = _; operand } -> operand_type scope operand
  | Parse.Variable name -> (
      match lookup scope name with
      | Some (Bound_local local) -> Typed (Some_scalar (Local.scalar local))
      | Some (Bound_counter counter) -> Typed (Some_scalar (Local.scalar (counter_local counter)))
      | Some (Bound_global global) -> Typed (Some_scalar (Global.scalar global))
      | Some (Bound_array_global _ | Bound_array_parameter _ | Bound_function _ | Bound_void _ | Bound_print _ | Bound_line | Bound_builtin _) | None -> Not_scalar)
  | Parse.Call { callee; arguments = _ } -> (
      match lookup scope callee with
      | Some (Bound_function func) -> Typed (Some_scalar (Func.gives func))
      | Some (Bound_builtin builtin) -> Typed (builtin_scalar builtin)
      | Some (Bound_void _) -> Not_scalar
      | Some
          ( Bound_local _ | Bound_counter _ | Bound_global _ | Bound_array_global _ | Bound_array_parameter _
          | Bound_print _ | Bound_line )
      | None ->
          Not_scalar)
  | Parse.Index { array; index = _ } -> (
      match lookup scope array with
      | Some (Bound_array_global global) -> Typed (Some_scalar (Array_global.scalar global))
      | Some (Bound_array_parameter local) -> Typed (Some_scalar (Array_local.scalar local))
      | Some (Bound_local _ | Bound_counter _ | Bound_global _ | Bound_function _ | Bound_void _ | Bound_print _ | Bound_line | Bound_builtin _)
      | None ->
          Not_scalar)
  | Parse.Length _ -> Typed (Some_scalar i64_scalar)
  | Parse.Grouped { at = _; grouped } -> expr_type scope grouped

and arithmetic_type scope = function
  | Parse.Operand o -> operand_type scope o
  | Parse.Binary { operator = _; at = _; left; right } -> (
      match arithmetic_type scope left with Typed t -> Typed t | (Literal | Not_scalar) as l -> either_typing l (arithmetic_type scope right))

and expr_type scope = function
  | Parse.Arithmetic s -> arithmetic_type scope s
  | Parse.Choose { condition = _; chosen; otherwise } -> (
      match expr_type scope chosen with Typed t -> Typed t | (Literal | Not_scalar) as c -> either_typing c (expr_type scope otherwise))

let rec operand_literal = function
  | Parse.Integer { value = _; at } -> Some at
  | Parse.F64_literal _ -> None
  | Parse.Negated { at = _; operand } -> operand_literal operand
  | Parse.Variable _ -> None
  | Parse.Call { callee = _; arguments = _ } -> None
  | Parse.Index { array = _; index = _ } | Parse.Length _ -> None
  | Parse.Grouped { at = _; grouped } -> branch_literal grouped

and arithmetic_literal = function
  | Parse.Operand o -> operand_literal o
  | Parse.Binary { operator = _; at = _; left; right } -> (
      match arithmetic_literal left with Some at -> Some at | None -> arithmetic_literal right)

and branch_literal = function
  | Parse.Arithmetic s -> arithmetic_literal s
  | Parse.Choose { condition = _; chosen; otherwise } -> (
      match branch_literal chosen with Some at -> Some at | None -> branch_literal otherwise)

let constant : type k. k scalar -> Parse.Magnitude.t -> Parse.position -> (k operand, refusal) result =
 fun want value at ->
  match want with
  | Integer_scalar integer ->
      let bits = Parse.Magnitude.bits value in
      if Int64.unsigned_compare bits (largest_bits integer) > 0 then Error (Literal_too_large { at; integer })
      else Ok (Constant (value_of integer bits))
  | F64_scalar -> Error (Integer_literal_where_f64 at)

let f64_constant : type k. k scalar -> Parse.F64.t -> Parse.position -> (k operand, refusal) result =
 fun want value at ->
  match want with
  | Integer_scalar integer -> Error (F64_where_integer { at; wanted = integer })
  | F64_scalar -> Ok (F64_constant (F64.of_parse value))

let widens narrower wider =
  narrower <> wider
  && Int64.compare (value_bits (least wider)) (value_bits (least narrower)) <= 0
  && Int64.unsigned_compare (value_bits (largest narrower)) (value_bits (largest wider)) <= 0

let negated_constant : type k. k scalar -> Parse.Magnitude.t -> Parse.position -> (k operand, refusal) result =
 fun want value at ->
  match want with
  | Integer_scalar ((U8 | U32 | U64) as integer) -> Error (Unsigned_negation { at; integer })
  | Integer_scalar ((I32 | I64) as integer) ->
      let bits = Parse.Magnitude.bits value in
      if Int64.unsigned_compare bits (Int64.neg (value_bits (least integer))) > 0 then Error (Literal_too_small { at; integer })
      else Ok (Constant (value_of integer (Int64.neg bits)))
  | F64_scalar -> Error (Integer_literal_where_f64 at)

let negated_f64_constant : type k. k scalar -> Parse.F64.t -> Parse.position -> (k operand, refusal) result =
 fun want value at ->
  match want with
  | Integer_scalar integer -> Error (F64_where_integer { at; wanted = integer })
  | F64_scalar -> Ok (F64_constant (F64.negated (F64.of_parse value)))

let small value = Int64.unsigned_compare (Parse.Magnitude.bits value) 2L <= 0
let small_f64 value = List.mem (Parse.F64.bits value) [ 0L; 0x3FF0000000000000L; 0x4000000000000000L ]

let rec bare = function
  | Parse.Grouped { at = _; grouped = Parse.Arithmetic (Parse.Operand o) } -> bare o
  | ( Parse.Grouped { at = _; grouped = Parse.Arithmetic (Parse.Binary _) | Parse.Choose _ }
    | Parse.Integer _ | Parse.F64_literal _ | Parse.Negated _ | Parse.Variable _ | Parse.Call _ | Parse.Index _ | Parse.Length _ ) as o ->
      o

let zero_divisor value at = if Int64.equal (Parse.Magnitude.bits value) 0L then Error (Zero_divisor at) else Ok ()

let divisor operator right =
  match (operator, right) with
  | (Parse.Add | Parse.Subtract | Parse.Multiply), (Parse.Operand _ | Parse.Binary _) | (Parse.Divide | Parse.Remainder), Parse.Binary _ -> Ok ()
  | (Parse.Divide | Parse.Remainder), Parse.Operand o -> (
      match bare o with
      | Parse.Integer { value; at } -> zero_divisor value at
      | Parse.Negated { at = _; operand } -> (
          match bare operand with
          | Parse.Integer { value; at } -> zero_divisor value at
          | Parse.F64_literal _ | Parse.Negated _ | Parse.Variable _ | Parse.Call _ | Parse.Index _ | Parse.Length _ | Parse.Grouped _ -> Ok ())
      | Parse.F64_literal _ | Parse.Variable _ | Parse.Call _ | Parse.Index _ | Parse.Length _ | Parse.Grouped _ -> Ok ())

let held scope name =
  match lookup scope name with
  | Some (Bound_array_global global) -> Ok (Some_held (Global_held global))
  | Some (Bound_array_parameter local) -> Ok (Some_held (Local_held local))
  | Some (Bound_local local) -> Error (Scalar_where_array { at = name.Parse.at; found = Some_scalar (Local.scalar local) })
  | Some (Bound_counter counter) ->
      Error (Scalar_where_array { at = name.Parse.at; found = Some_scalar (Local.scalar (counter_local counter)) })
  | Some (Bound_global global) -> Error (Scalar_where_array { at = name.Parse.at; found = Some_scalar (Global.scalar global) })
  | Some (Bound_function _ | Bound_void _ | Bound_print _ | Bound_line | Bound_builtin _) -> Error (Not_a_value name)
  | None -> Error (Unknown_name name)

let gives : type h k. h held -> Parse.name -> k scalar -> ((h, k) same, refusal) result =
 fun held array want ->
  let found = held_scalar held in
  match same_scalar found want with
  | Some Same -> Ok Same
  | None -> Error (Array_gives { at = array; wanted = Some_scalar want; found = Some_scalar found })

let length_gives : type k. Parse.name -> k scalar -> ((integer_valued, k) same, refusal) result =
 fun array want ->
  match same_scalar i64_scalar want with
  | Some Same -> Ok Same
  | None -> Error (Length_gives { at = array; wanted = Some_scalar want })


let untyped attempt literal =
  let* _ = attempt in
  match literal with Some at -> Error (Untyped_literal at) | None -> attempt

let proved : type k. (string * bound) list -> k held -> Parse.arithmetic -> k Proof.t option =
 fun scope held -> function
  | Parse.Operand o -> (
      match bare o with
      | Parse.Variable name -> (
          match lookup scope name with
          | Some (Bound_counter (Proved proof)) -> (
              match same_held (Proof.held proof) held with Some Same -> Some proof | None -> None)
          | Some (Bound_counter (Unproved _))
          | Some
              ( Bound_local _ | Bound_global _ | Bound_array_global _ | Bound_array_parameter _ | Bound_function _
              | Bound_void _ | Bound_print _ | Bound_line | Bound_builtin _ )
          | None ->
              None)
      | Parse.Integer _ | Parse.F64_literal _ | Parse.Negated _ | Parse.Call _ | Parse.Index _ | Parse.Length _ | Parse.Grouped _ -> None)
  | Parse.Binary _ -> None

let operator_of : type k. k scalar -> Parse.position -> Parse.operator -> (k operator, refusal) result =
 fun want at -> function
  | Parse.Add -> Ok Add
  | Parse.Subtract -> Ok Subtract
  | Parse.Multiply -> Ok Multiply
  | Parse.Divide -> Ok Divide
  | Parse.Remainder -> ( match want with Integer_scalar _ -> Ok Remainder | F64_scalar -> Error (F64_remainder at))

type paired = Paired : 'k scalar * 'k arithmetic * 'k arithmetic -> paired

let rec operand : type k. (string * bound) list -> k scalar -> Parse.operand -> (k arithmetic, refusal) result =
 fun scope want o ->
  match bare o with
  | Parse.Integer { value; at } -> (
      match want with
      | F64_scalar -> Error (Integer_literal_where_f64 at)
      | Integer_scalar _ ->
          if small value then
            let* found = constant want value at in
            Ok (Operand found)
          else Error (Untyped_literal at))
  | Parse.F64_literal { value; at } -> (
      match want with
      | Integer_scalar integer -> Error (F64_where_integer { at; wanted = integer })
      | F64_scalar ->
          if small_f64 value then
            let* found = f64_constant want value at in
            Ok (Operand found)
          else Error (F64_bare_literal at))
  | Parse.Negated { at; operand = negated } -> negation scope want at (bare negated)
  | Parse.Variable name -> (
      let read : type j. j Local.t -> (k arithmetic, refusal) result =
       fun local ->
        let found = Local.scalar local in
        match same_scalar found want with
        | Some Same -> Ok (Operand (Read local))
        | None -> Error (Type_mismatch { at = name; wanted = Some_scalar want; found = Some_scalar found })
      in
      match lookup scope name with
      | Some (Bound_local local) -> read local
      | Some (Bound_counter counter) -> read (counter_local counter)
      | Some (Bound_global global) -> (
          let found = Global.scalar global in
          match same_scalar found want with
          | Some Same -> Ok (Operand (Read_global global))
          | None -> Error (Type_mismatch { at = name; wanted = Some_scalar want; found = Some_scalar found }))
      | Some (Bound_array_global _ | Bound_array_parameter _) -> Error (Array_where_scalar { at = name.Parse.at; wanted = Some_scalar want })
      | Some (Bound_function _ | Bound_void _ | Bound_print _ | Bound_line | Bound_builtin _) -> Error (Not_a_value name)
      | None -> Error (Unknown_name name))
  | Parse.Call { callee; arguments } -> (
      match lookup scope callee with
      | Some (Bound_function func) -> (
          let found = Func.gives func in
          match same_scalar found want with
          | None -> Error (Type_mismatch { at = callee; wanted = Some_scalar want; found = Some_scalar found })
          | Some Same ->
              let* arguments = passed scope callee (Func.parameters func) arguments in
              Ok (Operand (Call { func; arguments })))
      | Some (Bound_builtin builtin) ->
          let* found = builtin_call scope want callee arguments builtin in
          Ok (Operand found)
      | Some (Bound_print _ | Bound_line | Bound_void _) -> Error (No_value callee)
      | Some (Bound_local _ | Bound_counter _ | Bound_global _ | Bound_array_global _ | Bound_array_parameter _)
      | None ->
          Error (Unknown_function callee))
  | Parse.Index { array; index } -> (
      match held scope array with
      | Error refusal -> Error refusal
      | Ok (Some_held held) -> (
          match gives held array want with
          | Error refusal -> Error refusal
          | Ok Same -> (
              match proved scope held index with
              | Some proof -> Ok (Operand (Index_proved proof))
              | None ->
                  let* index = declared_arithmetic scope i64_scalar index in
                  Ok (Operand (Index { held; index })))))
  | Parse.Length array -> (
      match held scope array with
      | Error refusal -> Error refusal
      | Ok (Some_held held) -> (
          match length_gives array want with Error refusal -> Error refusal | Ok Same -> Ok (Operand (Length held))))
  | Parse.Grouped { at = _; grouped = Parse.Arithmetic grouped } -> arithmetic scope want grouped
  | Parse.Grouped { at = _; grouped = Parse.Choose { condition = tested; chosen; otherwise } } ->
      let* condition = condition scope tested in
      let* chosen = expr scope want chosen in
      let* otherwise = expr scope want otherwise in
      Ok (Operand (Chosen { condition; chosen; otherwise }))

and negation : type k. (string * bound) list -> k scalar -> Parse.position -> Parse.operand -> (k arithmetic, refusal) result =
 fun scope want at negated ->
  let negate () =
    match want with
    | Integer_scalar ((U8 | U32 | U64) as integer) -> Error (Unsigned_negation { at; integer })
    | Integer_scalar (I32 | I64) | F64_scalar ->
        let* negated = operand scope want negated in
        Ok (Operand (Negate negated))
  in
  match negated with
  | Parse.Integer { value; at = _ } -> (
      match want with
      | F64_scalar -> Error (Integer_literal_where_f64 at)
      | Integer_scalar _ ->
          if small value then
            let* found = negated_constant want value at in
            Ok (Operand found)
          else Error (Untyped_literal at))
  | Parse.F64_literal { value; at = _ } -> (
      match want with
      | Integer_scalar integer -> Error (F64_where_integer { at; wanted = integer })
      | F64_scalar ->
          if small_f64 value then
            let* found = negated_f64_constant want value at in
            Ok (Operand found)
          else Error (F64_bare_literal at))
  | Parse.Negated _ | Parse.Variable _ | Parse.Call _ | Parse.Index _ | Parse.Length _ | Parse.Grouped _ -> negate ()

and arithmetic : type k. (string * bound) list -> k scalar -> Parse.arithmetic -> (k arithmetic, refusal) result =
 fun scope want -> function
  | Parse.Operand o -> operand scope want o
  | Parse.Binary { operator; at; left; right } ->
      let* checked_operator = operator_of want at operator in
      let* left = arithmetic scope want left in
      let* () = match want with Integer_scalar _ -> divisor operator right | F64_scalar -> Ok () in
      let* right = arithmetic scope want right in
      Ok (Binary (checked_operator, left, right))

and expr : type k. (string * bound) list -> k scalar -> Parse.expr -> (k expr, refusal) result =
 fun scope want -> function
  | Parse.Arithmetic s ->
      let* s = arithmetic scope want s in
      Ok (Arithmetic s)
  | Parse.Choose { condition = tested; chosen; otherwise } ->
      let* condition = condition scope tested in
      let* chosen = expr scope want chosen in
      let* otherwise = expr scope want otherwise in
      Ok (Choose { condition; chosen; otherwise })

and comparison scope (Parse.Compare (relation, left, right)) =
  let* found = paired scope left right in
  match found with Paired (_, left, right) -> Ok (Compare (relation_of relation, left, right))

and condition scope = function
  | Parse.Compared { at = _; compared } ->
      let* compared = comparison scope compared in
      Ok (Compared compared)
  | Parse.And { at = _; left; right } ->
      let* left = condition scope left in
      let* right = condition scope right in
      Ok (And (left, right))
  | Parse.Or { at = _; left; right } ->
      let* left = condition scope left in
      let* right = condition scope right in
      Ok (Or (left, right))
  | Parse.Not { at = _; negated } ->
      let* negated = condition scope negated in
      Ok (Not negated)

and paired scope left right =
  let typed : type k. k scalar -> (paired, refusal) result =
   fun want ->
    let* left = arithmetic scope want left in
    let* right = arithmetic scope want right in
    Ok (Paired (want, left, right))
  in
  match either_typing (arithmetic_type scope left) (arithmetic_type scope right) with
  | Typed (Some_scalar want) -> typed want
  | Literal | Not_scalar -> (
      match arithmetic_literal left with
      | Some at -> untyped (typed i64_scalar) (Some at)
      | None -> untyped (typed i64_scalar) (arithmetic_literal right))

and declared : type k. (string * bound) list -> k scalar -> Parse.expr -> (k expr, refusal) result =
 fun scope want e ->
  match e with
  | Parse.Arithmetic s ->
      let* s = declared_arithmetic scope want s in
      Ok (Arithmetic s)
  | Parse.Choose { condition = tested; chosen; otherwise } ->
      let* condition = condition scope tested in
      let* chosen = declared scope want chosen in
      let* otherwise = declared scope want otherwise in
      Ok (Choose { condition; chosen; otherwise })

and declared_arithmetic : type k. (string * bound) list -> k scalar -> Parse.arithmetic -> (k arithmetic, refusal) result =
 fun scope want s ->
  let typed () = match arithmetic_type scope s with Typed _ -> arithmetic scope want s | Literal | Not_scalar -> untyped (arithmetic scope want s) (arithmetic_literal s) in
  match s with
  | Parse.Binary _ -> typed ()
  | Parse.Operand o -> (
      match bare o with
      | Parse.Integer { value; at } ->
          let* found = constant want value at in
          Ok (Operand found)
      | Parse.F64_literal { value; at } ->
          let* found = f64_constant want value at in
          Ok (Operand found)
      | Parse.Grouped { at = _; grouped = Parse.Arithmetic grouped } -> declared_arithmetic scope want grouped
      | Parse.Grouped { at = _; grouped = Parse.Choose { condition = tested; chosen; otherwise } } ->
          let* condition = condition scope tested in
          let* chosen = declared scope want chosen in
          let* otherwise = declared scope want otherwise in
          Ok (Operand (Chosen { condition; chosen; otherwise }))
      | Parse.Negated { at; operand = negated } -> (
          match bare negated with
          | Parse.Integer { value; at = _ } ->
              let* found = negated_constant want value at in
              Ok (Operand found)
          | Parse.F64_literal { value; at = _ } ->
              let* found = negated_f64_constant want value at in
              Ok (Operand found)
          | Parse.Negated _ | Parse.Variable _ | Parse.Call _ | Parse.Index _ | Parse.Length _ | Parse.Grouped _ -> typed ())
      | Parse.Variable _ | Parse.Call _ | Parse.Index _ | Parse.Length _ -> typed ())

and builtin_call : type k. (string * bound) list -> k scalar -> Parse.name -> Parse.expr list -> builtin -> (k operand, refusal) result =
 fun scope want callee arguments builtin ->
  let one () =
    match arguments with
    | [ argument ] -> Ok argument
    | [] | _ :: _ :: _ -> Error (Argument_count { at = callee; wanted = 1; found = List.length arguments })
  in
  let mismatch found = Error (Type_mismatch { at = callee; wanted = Some_scalar want; found }) in
  match builtin with
  | Takes_sqrt -> (
      match want with
      | Integer_scalar integer -> Error (F64_where_integer { at = callee.Parse.at; wanted = integer })
      | F64_scalar ->
          let* argument = one () in
          let* argument = declared scope want argument in
          Ok (Sqrt argument))
  | Converts_to_f64 -> (
      match want with
      | Integer_scalar integer -> Error (F64_where_integer { at = callee.Parse.at; wanted = integer })
      | F64_scalar -> (
          let* argument = one () in
          match expr_type scope argument with
          | Typed (Some_scalar (Integer_scalar _ as scalar)) ->
              let* argument = declared scope scalar argument in
              Ok (To_f64 argument)
          | Typed (Some_scalar F64_scalar as found) -> Error (No_conversion { at = callee; found })
          | Literal | Not_scalar ->
              let* argument = untyped (expr scope i64_scalar argument) (branch_literal argument) in
              Ok (To_f64 argument)))
  | Widens_to wider -> (
      match same_scalar (Integer_scalar wider) want with
      | None -> mismatch (Some_scalar (Integer_scalar wider))
      | Some Same -> (
          let* argument = one () in
          match expr_type scope argument with
          | Typed (Some_scalar (Integer_scalar narrower as scalar)) ->
              if widens narrower wider then
                let* argument = declared scope scalar argument in
                Ok (Widened { argument; wider })
              else Error (No_conversion { at = callee; found = Some_scalar scalar })
          | Typed (Some_scalar F64_scalar as found) -> Error (No_conversion { at = callee; found })
          | Literal | Not_scalar ->
              let* argument = untyped (expr scope i64_scalar argument) (branch_literal argument) in
              Ok (Widened { argument; wider })))
  | Rounds_to_i64 rounding -> (
      match same_scalar i64_scalar want with
      | None -> mismatch (Some_scalar i64_scalar)
      | Some Same -> (
          let* argument = one () in
          match expr_type scope argument with
          | Typed (Some_scalar (Integer_scalar _) as found) -> Error (No_conversion { at = callee; found })
          | Typed (Some_scalar F64_scalar) | Literal | Not_scalar ->
              let* argument = declared scope F64_scalar argument in
              Ok (Rounded_to_i64 { argument; rounding })))

and passed scope callee parameters arguments =
  let wanted = List.length parameters and found = List.length arguments in
  if wanted <> found then Error (Argument_count { at = callee; wanted; found })
  else
    let rec each acc = function
      | [] -> Ok (List.rev acc)
      | (Scalar_parameter local, argument) :: rest ->
          let* argument = declared scope (Local.scalar local) argument in
          each (Scalar_argument { parameter = local; value = argument } :: acc) rest
      | (Array_parameter local, argument) :: rest ->
          let* held = array_argument scope (Array_local.scalar local) argument in
          each (Array_argument { parameter = local; array = held } :: acc) rest
    in
    each [] (List.combine parameters arguments)

and array_argument : type k. (string * bound) list -> k scalar -> Parse.expr -> (k array_expr, refusal) result =
 fun scope wanted e ->
  let chosen_held tested chosen otherwise =
    let* condition = condition scope tested in
    let* chosen = array_argument scope wanted chosen in
    let* otherwise = array_argument scope wanted otherwise in
    Ok (Choose_held { condition; chosen; otherwise })
  in
  let scalar () =
    let where found = Error (Scalar_where_array { at = Parse.expr_start e; found }) in
    match expr_type scope e with
    | Typed found -> where found
    | Literal -> where (Some_scalar i64_scalar)
    | Not_scalar ->
        let* _ = expr scope i64_scalar e in
        where (Some_scalar i64_scalar)
  in
  match e with
  | Parse.Choose { condition; chosen; otherwise } -> chosen_held condition chosen otherwise
  | Parse.Arithmetic (Parse.Binary _) -> scalar ()
  | Parse.Arithmetic (Parse.Operand o) -> (
      match bare o with
      | Parse.Variable name -> (
          match held scope name with
          | Error refusal -> Error refusal
          | Ok (Some_held held) -> (
              let found = held_scalar held in
              match same_scalar found wanted with
              | Some Same -> Ok (Held held)
              | None -> Error (Array_mismatch { at = name; wanted = Some_scalar wanted; found = Some_scalar found })))
      | Parse.Grouped { at = _; grouped = Parse.Choose { condition; chosen; otherwise } } -> chosen_held condition chosen otherwise
      | Parse.Grouped { at = _; grouped = Parse.Arithmetic _ } | Parse.Integer _ | Parse.F64_literal _ | Parse.Negated _ | Parse.Call _ | Parse.Index _ | Parse.Length _ -> scalar ())

let printed_array scope = function
  | Parse.Arithmetic (Parse.Operand o) -> (
      match bare o with
      | Parse.Variable name -> (
          match lookup scope name with
          | Some (Bound_array_global _ | Bound_array_parameter _) -> Some name
          | Some
              ( Bound_local _ | Bound_counter _ | Bound_global _ | Bound_function _ | Bound_void _ | Bound_print _ | Bound_line
              | Bound_builtin _ )
          | None ->
              None)
      | Parse.Integer _ | Parse.F64_literal _ | Parse.Negated _ | Parse.Call _ | Parse.Index _ | Parse.Length _ | Parse.Grouped _ -> None)
  | Parse.Arithmetic (Parse.Binary _) | Parse.Choose _ -> None

let printed scope printer ending e =
  match printed_array scope e with
  | Some name -> Error (Array_printed { at = name.Parse.at; printer })
  | None -> (
  match expr_type scope e with
  | Typed (Some_scalar want) ->
      let* value = declared scope want e in
      Ok (Print { ending; value })
  | Literal | Not_scalar ->
      let* value = untyped (expr scope i64_scalar e) (branch_literal e) in
      Ok (Print { ending; value }))

let step_at = function
  | Parse.Assign { target; value = _ } -> target.Parse.at
  | Parse.Assign_index { array; index = _; value = _ } -> array.Parse.at
  | Parse.Push { array; value = _ } -> array.Parse.at
  | Parse.Invoke { callee; arguments = _ } -> callee.Parse.at
  | Parse.Expect { at; relation = _; actual = _; expected = _ } -> at
  | Parse.If { at; condition = _; chosen = _; otherwise = _ } -> at
  | Parse.Return { at; value = _ } -> at
  | Parse.Return_nothing { at } -> at
  | Parse.Jump { at; jump = _ } -> at
  | Parse.Loop (Parse.While { at; condition = _; body = _ }) -> at
  | Parse.Loop (Parse.Range { counter; lo = _; hi = _; body = _ }) -> counter.Parse.at

let binding_at = function
  | Parse.Scalar_binding { Parse.at; bound = _; typed = _; init = _ } -> at
  | Parse.Array_binding { at; bound = _; element = _; elements = _ } -> at

let binding_name = function
  | Parse.Scalar_binding { Parse.at = _; bound; typed = _; init = _ } -> bound
  | Parse.Array_binding { at = _; bound; element = _; elements = _ } -> bound

let statement_at = function
  | Parse.Const b -> binding_at b
  | Parse.Let { Parse.at; bound = _; typed = _; init = _ } -> at
  | Parse.Function { named; parameters = _; gives = _; body = _ } -> named.Parse.at
  | Parse.Step s -> step_at s

let rec exit_of = function
  | Parse.Return _ | Parse.Return_nothing _ -> Some Returned
  | Parse.Jump { at = _; jump } -> Some (Jumped jump)
  | Parse.If { at = _; condition = _; chosen; otherwise } -> (
      let last steps = match List.rev steps with found :: _ -> exit_of found | [] -> None in
      match (last chosen, last otherwise) with
      | Some chosen, Some otherwise -> Some (if chosen = otherwise then chosen else Branched)
      | None, (Some _ | None) | Some _, None -> None)
  | Parse.Assign _ | Parse.Assign_index _ | Parse.Push _ | Parse.Invoke _ | Parse.Expect _ | Parse.Loop _ -> None

module Walk_block_to_list_every_local_it_assigns = struct
  let rec step : type r j. some_local list -> (r, j) step -> some_local list =
   fun found -> function
    | Assign { local; value = _ } -> Some_local (Let_local.local local) :: found
    | If { condition = _; chosen; otherwise } -> List.fold_left statement (List.fold_left statement found chosen) otherwise
    | Loop (While { condition = _; body }) -> List.fold_left looped found body
    | Loop (Range { counter = _; limit = _; lo = _; hi = _; body; lengths = _; guard = _ }) -> List.fold_left looped found body
    | Print _ | Draw_line _ | Assign_index _ | Assign_proved _ | Push _ | Expect _ | Run _ | Return _ | Loop_jump _ -> found

  and looped : type r j. some_local list -> (r, j) looped -> some_local list = fun found -> function Bind_each _ -> found | Each s -> step found s

  and statement : type r j. some_local list -> (r, j) statement -> some_local list = fun found -> function Bind _ -> found | Step s -> step found s

  let walk statements = List.fold_left statement [] statements
end

let local_index = function Some_local local -> Frame_slot.index (Local.frame_slot local)

let assigned lets assigns =
  let reassigned (_, local) = List.exists (fun l -> local_index l = local_index local) assigns in
  match List.find_opt (fun bound -> not (reassigned bound)) lets with
  | Some (name, _) -> Error (Never_assigned name)
  | None -> Ok ()

type initialized = Initialized : 'k scalar * 'k expr -> initialized

let bound_once scope bound typed init =
  if Option.is_some (lookup scope bound) then Error (Bound_twice bound)
  else
    match scalar_of typed with
    | Some_scalar scalar ->
        let* init = declared scope scalar init in
        Ok (Initialized (scalar, init))

let bind_scalar scope local binding { Parse.at = _; bound; typed; init } =
  let* found = bound_once scope bound typed init in
  match found with
  | Initialized (scalar, init) ->
      let id = Local.make local scalar binding in
      Ok (Some_local id, Store { local = id; init })

let bound_local = function Some_local local -> Bound_local local

let bind scope local = function
  | Parse.Scalar_binding found -> bind_scalar scope local Const found
  | Parse.Array_binding { at = _; bound; element = _; elements = _ } -> Error (Array_binding bound)

let nested_at = function Parse.Nested_const b -> binding_at b | Parse.Nested_step s -> step_at s

include Loop_facts

let outside_any_loop at jump = Error (Jump_outside_loop { jump; at })
let inside_a_loop _ jump = Ok (jump_of jump)

let rec step : type r k j.
    (string * bound) list -> (r, k) returning -> (Parse.position -> Parse.jump -> (j, refusal) result) -> int -> Parse.step -> ((r, j) step * int, refusal) result =
 fun scope returning jumping local -> function
  | Parse.If { at = _; condition = tested; chosen; otherwise } ->
      let* condition = condition scope tested in
      let* chosen, local = steps scope returning jumping local chosen in
      let* otherwise, local = steps scope returning jumping local otherwise in
      Ok (If { condition; chosen; otherwise }, local)
  | Parse.Loop found ->
      let* found, local = loop scope returning local found in
      Ok (Loop found, local)
  | Parse.Return { at; value } ->
      let* value = returning.value scope at value in
      Ok (Return value, local)
  | Parse.Return_nothing { at } ->
      let* nothing = returning.nothing at in
      Ok (Return nothing, local)
  | Parse.Jump { at; jump } ->
      let* jump = jumping at jump in
      Ok (Loop_jump jump, local)
  | Parse.Invoke { callee; arguments } ->
      let* found =
        match lookup scope callee with
        | Some (Bound_print ending) -> (
            match arguments with
            | [ argument ] -> printed scope callee ending argument
            | [] | _ :: _ :: _ -> Error (Argument_count { at = callee; wanted = 1; found = List.length arguments }))
        | Some Bound_line -> (
            match arguments with
            | [ x1; y1; x2; y2 ] ->
                let* x1 = declared scope F64_scalar x1 in
                let* y1 = declared scope F64_scalar y1 in
                let* x2 = declared scope F64_scalar x2 in
                let* y2 = declared scope F64_scalar y2 in
                Ok (Draw_line { x1; y1; x2; y2 })
            | [] | [ _ ] | [ _; _ ] | [ _; _; _ ] | _ :: _ :: _ :: _ :: _ :: _ ->
                Error (Argument_count { at = callee; wanted = 4; found = List.length arguments }))
        | Some (Bound_function _ | Bound_builtin _) -> Error (Value_dropped callee)
        | Some (Bound_void func) ->
            let* arguments = passed scope callee (Func.parameters func) arguments in
            Ok (Run { func; arguments })
        | Some (Bound_local _ | Bound_counter _ | Bound_global _ | Bound_array_global _ | Bound_array_parameter _)
        | None ->
            Error (Unknown_function callee)
      in
      Ok (found, local)
  | Parse.Expect { at; relation; actual; expected } ->
      let* found =
        match arithmetic_type scope actual with
        | Literal | Not_scalar ->
            let* _ = untyped (arithmetic scope i64_scalar actual) (arithmetic_literal actual) in
            Error (Untyped_literal at)
        | Typed (Some_scalar want) ->
            let* actual = arithmetic scope want actual in
            let* expected = declared_arithmetic scope want expected in
            Ok (Expect { at = position_of at; relation = relation_of relation; actual; expected })
      in
      Ok (found, local)
  | Parse.Assign { target; value } ->
      let* found =
        match lookup scope target with
        | Some (Bound_local local) -> (
            match Let_local.of_local local with
            | Some assigned ->
                let* value = declared scope (Local.scalar local) value in
                Ok (Assign { local = assigned; value })
            | None -> Error (Not_assignable target))
        | Some (Bound_array_global _ | Bound_array_parameter _) -> Error (Array_assigned target)
        | Some (Bound_counter _ | Bound_global _ | Bound_function _ | Bound_void _ | Bound_print _ | Bound_line | Bound_builtin _) ->
            Error (Not_assignable target)
        | None -> Error (Unknown_name target)
      in
      Ok (found, local)
  | Parse.Assign_index { array; index; value } ->
      let* found = held scope array in
      let* found =
        match found with
        | Some_held held -> (
            match proved scope held index with
            | Some proof ->
                let* value = declared scope (held_scalar held) value in
                Ok (Assign_proved { proof; value })
            | None ->
                let* index = declared_arithmetic scope i64_scalar index in
                let* value = declared scope (held_scalar held) value in
                Ok (Assign_index { held; index; value }))
      in
      Ok (found, local)
  | Parse.Push { array; value } -> (
      let* found = held scope array in
      match found with
      | Some_held held ->
          let* value = declared scope (held_scalar held) value in
          Ok (Push { held; value }, local))

and steps : type r k j.
    (string * bound) list -> (r, k) returning -> (Parse.position -> Parse.jump -> (j, refusal) result) -> int -> Parse.step list -> ((r, j) statement list * int, refusal) result =
 fun scope returning jumping local parsed ->
  let rec go local acc exited = function
    | [] -> Ok (List.rev acc, local)
    | found :: rest -> (
        match exited with
        | Some exit -> Error (Unreachable { exit; at = step_at found })
        | None ->
            let exits = exit_of found in
            let* found, local = step scope returning jumping local found in
            go local (Step found :: acc) exits rest)
  in
  go local [] None parsed

and loop : type r k. (string * bound) list -> (r, k) returning -> int -> Parse.loop -> (r loop * int, refusal) result =
 fun scope returning local -> function
  | Parse.While { at = _; condition = tested; body } ->
      let* condition = condition scope tested in
      let* body, local = looped_body scope returning local body in
      Ok (While { condition; body }, local)
  | Parse.Range { counter = named; lo = low; hi = high; body } -> (
      if Option.is_some (lookup scope named) then Error (Bound_twice named)
      else
        match either_typing (arithmetic_type scope low) (arithmetic_type scope high) with
        | Typed (Some_scalar F64_scalar) -> Error (Range_f64_bounds (Parse.arithmetic_start low))
        | Typed (Some_scalar (Integer_scalar _)) | Literal | Not_scalar -> (
            let* found = paired scope low high in
            match found with
            | Paired (F64_scalar, _, _) -> Error (Range_f64_bounds (Parse.arithmetic_start low))
            | Paired ((Integer_scalar _ as scalar), lo, hi) ->
                let counter = Local.make local scalar Const in
                let limit = Local.make (local + 1) scalar Const in
                let range_proof = proof_of counter lo hi in
                let* body, local = looped_body ((named.Parse.spelling, Bound_counter range_proof) :: scope) returning (local + 2) body in
                Ok (range_with_lengths_and_guard returning.values ~counter ~limit ~lo ~hi range_proof body, local)))

and looped_body : type r k. (string * bound) list -> (r, k) returning -> int -> Parse.nested list -> ((r, jump) looped list * int, refusal) result =
 fun scope returning local body ->
  let rec go scope local acc exited = function
    | [] -> Ok (List.rev acc, local)
    | found :: rest -> (
        match exited with
        | Some exit -> Error (Unreachable { exit; at = nested_at found })
        | None -> (
            match found with
            | Parse.Nested_const b ->
                let* id, store = bind scope local b in
                go (((binding_name b).Parse.spelling, bound_local id) :: scope) (local + 1) (Bind_each store :: acc) None rest
            | Parse.Nested_step s ->
                let exits = exit_of s in
                let* s, local = step scope returning inside_a_loop local s in
                go scope local (Each s :: acc) exits rest))
  in
  go scope local [] None body

let statement scope returning local = function
  | Parse.Const b ->
      let* id, store = bind scope local b in
      Ok (((binding_name b).Parse.spelling, bound_local id) :: scope, local + 1, Bind store, None)
  | Parse.Let ({ Parse.at = _; bound; typed = _; init = _ } as found) ->
      let* id, store = bind_scalar scope local Let found in
      Ok ((bound.Parse.spelling, bound_local id) :: scope, local + 1, Bind store, Some (bound, id))
  | Parse.Step found ->
      let* found, local = step scope returning outside_any_loop local found in
      Ok (scope, local, Step found, None)
  | Parse.Function { named; parameters = _; gives = _; body = _ } -> Error (Nested_function named)

let block scope returning local body =
  let rec go scope local acc lets exited = function
    | [] -> Ok (List.rev acc, List.rev lets)
    | found :: rest -> (
        match exited with
        | Some exit -> Error (Unreachable { exit; at = statement_at found })
        | None ->
            let exits = match found with Parse.Step s -> exit_of s | Parse.Const _ | Parse.Let _ | Parse.Function _ -> None in
            let* scope, local, found, bound = statement scope returning local found in
            go scope local (found :: acc) (Option.to_list bound @ lets) exits rest)
  in
  let* body, lets = go scope local [] [] None body in
  let* () = assigned lets (Walk_block_to_list_every_local_it_assigns.walk body) in
  Ok body

let rec each_rebuilt rebuilt = function
  | [] -> Some []
  | found :: rest -> (
      match rebuilt found with
      | Some found -> Option.map (fun rest -> found :: rest) (each_rebuilt rebuilt rest)
      | None -> None)

module Walk_function_body_to_retype_it_as_returning_nothing_if_it_holds_no_return = struct
  let rec step : type r j. (r, j) step -> (nothing, j) step option = function
    | Print { ending; value } -> Some (Print { ending; value })
    | Draw_line { x1; y1; x2; y2 } -> Some (Draw_line { x1; y1; x2; y2 })
    | Assign { local; value } -> Some (Assign { local; value })
    | Assign_index { held; index; value } -> Some (Assign_index { held; index; value })
    | Assign_proved { proof; value } -> Some (Assign_proved { proof; value })
    | Push { held; value } -> Some (Push { held; value })
    | Expect { at; relation; actual; expected } -> Some (Expect { at; relation; actual; expected })
    | Run { func; arguments } -> Some (Run { func; arguments })
    | Return _ -> None
    | Loop_jump jump -> Some (Loop_jump jump)
    | If { condition; chosen; otherwise } -> (
        match (each_rebuilt statement chosen, each_rebuilt statement otherwise) with
        | Some chosen, Some otherwise -> Some (If { condition; chosen; otherwise })
        | None, (Some _ | None) | Some _, None -> None)
    | Loop (While { condition; body }) -> Option.map (fun body -> Loop (While { condition; body })) (each_rebuilt looped body)
    | Loop (Range { counter; limit; lo; hi; body; lengths; guard }) ->
        Option.map (fun body -> Loop (Range { counter; limit; lo; hi; body; lengths; guard })) (each_rebuilt looped body)

  and looped : type r j. (r, j) looped -> (nothing, j) looped option = function
    | Bind_each found -> Some (Bind_each found)
    | Each s -> Option.map (fun s -> Each s) (step s)

  and statement : type r j. (r, j) statement -> (nothing, j) statement option = function
    | Bind found -> Some (Bind found)
    | Step s -> Option.map (fun s -> Step s) (step s)

  let walk body = each_rebuilt statement body
end

let items scope element elements =
  let rec go acc = function
    | [] -> Ok (List.rev acc)
    | item :: rest ->
        let* item = declared scope element item in
        go (item :: acc) rest
  in
  go [] elements

let outside =
  {
    value = (fun _ at _ -> Error (Return_outside_function at));
    nothing = (fun at -> Error (Return_outside_function at));
    values = (fun _ -> []);
  }

let callable (_, binding) =
  match binding with
  | Bound_function _ | Bound_void _ | Bound_print _ | Bound_line | Bound_builtin _ | Bound_global _ | Bound_array_global _ -> true
  | Bound_local _ | Bound_counter _ | Bound_array_parameter _ -> false

let rec bound_parameters scope = function
  | [] -> Ok scope
  | ({ Parse.bound; takes = _ }, parameter) :: rest ->
      if Option.is_some (lookup scope bound) then Error (Bound_twice bound)
      else
        let binding =
          match parameter with Scalar_parameter local -> Bound_local local | Array_parameter local -> Bound_array_parameter local
        in
        bound_parameters ((bound.Parse.spelling, binding) :: scope) rest

type parsed = { library : Parse.program; program : Parse.program }
type library_refusal = Library_statement of Parse.position | Library_item of refusal
type refused = Program_refused of refusal | Library_refused of library_refusal

let library_refusal_text = function
  | Library_statement at -> Parse.refused_at "this is a statement; kava's library holds only consts and functions" at
  | Library_item refusal -> refusal_text refusal

let library_private spelling = String.starts_with ~prefix:"_" spelling

module Walk_parsed_program_to_list_the_library_functions_and_globals_it_reaches = struct
  let rec operand = function
    | Parse.Integer _ | Parse.F64_literal _ -> []
    | Parse.Negated { at = _; operand = negated } -> operand negated
    | Parse.Variable name -> [ name.Parse.spelling ]
    | Parse.Call { callee; arguments } -> callee.Parse.spelling :: List.concat_map expr arguments
    | Parse.Index { array; index } -> array.Parse.spelling :: arithmetic index
    | Parse.Length name -> [ name.Parse.spelling ]
    | Parse.Grouped { at = _; grouped } -> expr grouped

  and arithmetic = function
    | Parse.Operand o -> operand o
    | Parse.Binary { operator = _; at = _; left; right } -> arithmetic left @ arithmetic right

  and expr = function
    | Parse.Arithmetic a -> arithmetic a
    | Parse.Choose { condition = tested; chosen; otherwise } -> condition tested @ expr chosen @ expr otherwise

  and comparison (Parse.Compare (_, left, right)) = arithmetic left @ arithmetic right

  and condition = function
    | Parse.Compared { at = _; compared } -> comparison compared
    | Parse.And { at = _; left; right } | Parse.Or { at = _; left; right } -> condition left @ condition right
    | Parse.Not { at = _; negated } -> condition negated

  let rec step = function
    | Parse.Assign { target; value } -> target.Parse.spelling :: expr value
    | Parse.Assign_index { array; index; value } -> (array.Parse.spelling :: arithmetic index) @ expr value
    | Parse.Push { array; value } -> array.Parse.spelling :: expr value
    | Parse.Invoke { callee; arguments } -> callee.Parse.spelling :: List.concat_map expr arguments
    | Parse.Expect { at = _; relation = _; actual; expected } -> arithmetic actual @ arithmetic expected
    | Parse.If { at = _; condition = tested; chosen; otherwise } -> condition tested @ List.concat_map step chosen @ List.concat_map step otherwise
    | Parse.Return { at = _; value } -> expr value
    | Parse.Return_nothing { at = _ } -> []
    | Parse.Jump { at = _; jump = _ } -> []
    | Parse.Loop (Parse.While { at = _; condition = tested; body }) -> condition tested @ List.concat_map nested body
    | Parse.Loop (Parse.Range { counter; lo; hi; body }) ->
        (counter.Parse.spelling :: arithmetic lo) @ arithmetic hi @ List.concat_map nested body

  and nested = function Parse.Nested_const b -> statement (Parse.Const b) | Parse.Nested_step s -> step s

  and statement = function
    | Parse.Const (Parse.Scalar_binding { Parse.at = _; bound; typed = _; init }) -> bound.Parse.spelling :: expr init
    | Parse.Const (Parse.Array_binding { at = _; bound; element = _; elements }) -> bound.Parse.spelling :: List.concat_map expr elements
    | Parse.Let { Parse.at = _; bound; typed = _; init } -> bound.Parse.spelling :: expr init
    | Parse.Function { named; parameters; gives = _; body } ->
        (named.Parse.spelling :: List.map (fun { Parse.bound; takes = _ } -> bound.Parse.spelling) parameters) @ List.concat_map statement body
    | Parse.Step s -> step s

  let top = function
    | Parse.Function { named; parameters = _; gives = _; body = _ } -> Some named.Parse.spelling
    | Parse.Const b -> Some (binding_name b).Parse.spelling
    | Parse.Let _ | Parse.Step _ -> None

  let walk ~library program =
    let defined = List.filter_map (fun item -> Option.map (fun spelling -> (spelling, item)) (top item)) library in
    let rec reach reached = function
      | [] -> reached
      | spelling :: rest -> (
          if List.mem spelling reached then reach reached rest
          else
            match List.assoc_opt spelling defined with
            | Some item -> reach (spelling :: reached) (statement item @ rest)
            | None -> reach reached rest)
    in
    let reached = reach [] (List.filter (fun spelling -> not (library_private spelling)) (List.concat_map statement program)) in
    List.filter (fun item -> match top item with Some spelling -> List.mem spelling reached | None -> false) library
end

type checking = {
  scope : (string * bound) list;
  local : int;
  global : int;
  array : int;
  func : int;
  functions : func list;
  main : top list;
  lets : (Parse.name * some_local) list;
}

let rec checked_items ({ scope; local; global; array; func; functions; main; lets } as checking) = function
  | [] -> Ok checking
  | Parse.Function { named; parameters; gives; body } :: rest -> (
      if Option.is_some (lookup scope named) then Error (Bound_twice named)
      else
        let takes = List.map (fun { Parse.bound = _; takes } -> takes) parameters in
        let frame scope locals = bound_parameters (List.filter callable scope) (List.combine parameters locals) in
        match gives with
        | Parse.Gives annotation -> (
            match scalar_of annotation with
            | Some_scalar scalar ->
            let id = Func.make func takes scalar in
            let scope = (named.Parse.spelling, Bound_function id) :: scope in
            let locals = Func.parameters id in
            let* inner = frame scope locals in
            let returning =
              {
                value = (fun scope _ value -> declared scope scalar value);
                nothing = (fun at -> Error (Return_without_value at));
                values = (fun value -> [ value ]);
              }
            in
            let* body = block inner returning (List.length locals) body in
            let* body =
              match returning_block_of body with
              | None -> Error (Missing_return named)
              | Some ({ earlier; last = Ends_with_return gives } as block) -> (
                  match Walk_function_body_to_retype_it_as_returning_nothing_if_it_holds_no_return.walk earlier with
                  | Some statements -> Ok (Valued_returns_at_end { statements; gives })
                  | None -> Ok (Valued_returns_anywhere block))
              | Some ({ earlier = _; last = Ends_with_if _ } as block) -> Ok (Valued_returns_anywhere block)
            in
            checked_items { checking with scope; func = func + 1; functions = Valued { id; body } :: functions } rest)
        | Parse.Gives_nothing ->
            let id = Func.make func takes () in
            let scope = (named.Parse.spelling, Bound_void id) :: scope in
            let locals = Func.parameters id in
            let* inner = frame scope locals in
            let returning = { value = (fun _ at _ -> Error (Return_value_in_void at)); nothing = (fun _ -> Ok ()); values = (fun () -> []) } in
            let* body = block inner returning (List.length locals) body in
            let before_its_end =
              match returning_block_of body with
              | Some { earlier; last = Ends_with_return () } -> earlier
              | Some { earlier = _; last = Ends_with_if _ } | None -> body
            in
            let body =
              match Walk_function_body_to_retype_it_as_returning_nothing_if_it_holds_no_return.walk before_its_end with
              | Some statements -> Void_returns_at_end statements
              | None -> Void_returns_anywhere body
            in
            checked_items { checking with scope; func = func + 1; functions = Void { id; body } :: functions } rest)
  | Parse.Const (Parse.Scalar_binding { Parse.at = _; bound; typed; init }) :: rest -> (
      let* found = bound_once scope bound typed init in
      match found with
      | Initialized (scalar, init) ->
          let id = Global.make global scalar in
          checked_items
            { checking with scope = (bound.Parse.spelling, Bound_global id) :: scope; global = global + 1; main = Set_global { global = id; init } :: main }
            rest)
  | Parse.Const (Parse.Array_binding { at = _; bound; element; elements }) :: rest -> (
      if Option.is_some (lookup scope bound) then Error (Bound_twice bound)
      else
        match scalar_of element with
        | Some_scalar element ->
            let* elements = items scope element elements in
            let id = Array_global.make array element in
            checked_items
              {
                checking with
                scope = (bound.Parse.spelling, Bound_array_global id) :: scope;
                array = array + 1;
                main = Set_array_global { global = id; elements } :: main;
              }
              rest)
  | (Parse.Let _ | Parse.Step _) as found :: rest ->
      let* scope, local, found, bound = statement scope outside local found in
      checked_items { checking with scope; local; main = Statement found :: main; lets = Option.to_list bound @ lets } rest

let builtins =
  [ ("print_line", Bound_print Newline); ("print", Bound_print Same_line); ("line", Bound_line); ("sqrt", Bound_builtin Takes_sqrt); ("to_f64", Bound_builtin Converts_to_f64);
    ("to_u32", Bound_builtin (Widens_to U32)); ("to_u64", Bound_builtin (Widens_to U64)); ("to_i32", Bound_builtin (Widens_to I32));
    ("to_i64", Bound_builtin (Widens_to I64)); ("round_to_i64", Bound_builtin (Rounds_to_i64 Ties_to_even));
    ("truncate_to_i64", Bound_builtin (Rounds_to_i64 Toward_zero)) ]

let library_statement = function
  | Parse.Function _ | Parse.Const _ -> None
  | (Parse.Let _ | Parse.Step _) as found -> Some (Library_statement (statement_at found))

let program_checked from_library = function
  | { scope = _; local = _; global = _; array = _; func = _; functions = _; main = []; lets = _ } -> Error Nothing_runs
  | { scope = _; local = _; global = _; array = _; func = _; functions; main; lets } ->
      let main = List.rev main in
      let* () = assigned (List.rev lets) (Walk_block_to_list_every_local_it_assigns.walk (main_statements main)) in
      Ok ({ functions = List.rev functions; main = List.rev from_library.main @ main } : checked)

let run { library; program } =
  match List.find_map library_statement library with
  | Some refusal -> Error (Library_refused refusal)
  | None -> (
      let reached = Walk_parsed_program_to_list_the_library_functions_and_globals_it_reaches.walk ~library program in
      let start = { scope = builtins; local = 0; global = 0; array = 0; func = 0; functions = []; main = []; lets = [] } in
      match checked_items start reached with
      | Error refusal -> Error (Library_refused (Library_item refusal))
      | Ok from_library ->
          let exported = List.filter (fun (spelling, _) -> not (library_private spelling)) from_library.scope in
          let checked = Result.bind (checked_items { from_library with scope = exported; main = [] } program) (program_checked from_library) in
          Result.map_error (fun refusal -> Program_refused refusal) checked)

include Inline
