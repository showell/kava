type name = { spelling : string; at : Lex.position }

type call = { callee : name; argument : expr }
and operand = Integer of Int64.t | Variable of name | Call of call
and sum = Operand of operand | Add of sum * operand | Subtract of sum * operand
and expr = Sum of sum | Choose of { condition : comparison; chosen : expr; otherwise : expr }
and comparison = Less of sum * sum

type statement =
  | Let of { bound : name; init : expr }
  | Invoke of call
  | Function of { named : name; parameter : name; returns : expr }

type program = statement list
type refusal = Unexpected of Lex.token | Ended_early of Lex.position

let ( let* ) = Result.bind

let next end_at = function
  | [] -> Error (Ended_early end_at)
  | token :: rest -> Ok (token, rest)

let expect wanted end_at tokens =
  let* token, rest = next end_at tokens in
  if token.Lex.kind = wanted then Ok rest else Error (Unexpected token)

type continuation =
  | Opens_call
  | Adds of Lex.token list
  | Subtracts of Lex.token list
  | Compares of Lex.token list
  | Ends

let continuation = function
  | [] -> Ends
  | token :: rest -> (
      match token.Lex.kind with
      | Lex.Punctuation Lex.Open_paren -> Opens_call
      | Lex.Punctuation Lex.Plus -> Adds rest
      | Lex.Punctuation Lex.Minus -> Subtracts rest
      | Lex.Punctuation Lex.Less -> Compares rest
      | Lex.Punctuation
          ( Lex.Equals | Lex.Question | Lex.Colon | Lex.Semicolon | Lex.Close_paren | Lex.Open_brace
          | Lex.Close_brace )
      | Lex.Let | Lex.Function | Lex.Return | Lex.Name _ | Lex.Integer _ ->
          Ends)

let name end_at tokens =
  let* token, rest = next end_at tokens in
  match token.Lex.kind with
  | Lex.Name spelling -> Ok ({ spelling; at = token.Lex.at }, rest)
  | Lex.Let | Lex.Function | Lex.Return | Lex.Integer _ | Lex.Punctuation _ ->
      Error (Unexpected token)

let rec operand end_at tokens =
  let* token, rest = next end_at tokens in
  match token.Lex.kind with
  | Lex.Integer n -> Ok (Integer n, rest)
  | Lex.Name spelling -> (
      let named = { spelling; at = token.Lex.at } in
      match continuation rest with
      | Opens_call ->
          let* found, rest = call end_at named rest in
          Ok (Call found, rest)
      | Adds _ | Subtracts _ | Compares _ | Ends -> Ok (Variable named, rest))
  | Lex.Let | Lex.Function | Lex.Return | Lex.Punctuation _ -> Error (Unexpected token)

and call end_at callee tokens =
  let* rest = expect (Lex.Punctuation Lex.Open_paren) end_at tokens in
  let* argument, rest = expr end_at rest in
  let* rest = expect (Lex.Punctuation Lex.Close_paren) end_at rest in
  Ok ({ callee; argument }, rest)

and sum end_at tokens =
  let rec more left tokens =
    match continuation tokens with
    | Adds rest ->
        let* right, rest = operand end_at rest in
        more (Add (left, right)) rest
    | Subtracts rest ->
        let* right, rest = operand end_at rest in
        more (Subtract (left, right)) rest
    | Opens_call | Compares _ | Ends -> Ok (left, tokens)
  in
  let* first, rest = operand end_at tokens in
  more (Operand first) rest

and expr end_at tokens =
  let* left, rest = sum end_at tokens in
  match continuation rest with
  | Opens_call | Adds _ | Subtracts _ | Ends -> Ok (Sum left, rest)
  | Compares rest ->
      let* right, rest = sum end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Question) end_at rest in
      let* chosen, rest = expr end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Colon) end_at rest in
      let* otherwise, rest = expr end_at rest in
      Ok (Choose { condition = Less (left, right); chosen; otherwise }, rest)

let statement end_at tokens =
  let* token, rest = next end_at tokens in
  match token.Lex.kind with
  | Lex.Let ->
      let* bound, rest = name end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Equals) end_at rest in
      let* init, rest = expr end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Semicolon) end_at rest in
      Ok (Let { bound; init }, rest)
  | Lex.Function ->
      let* named, rest = name end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Open_paren) end_at rest in
      let* parameter, rest = name end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Close_paren) end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Open_brace) end_at rest in
      let* rest = expect Lex.Return end_at rest in
      let* returns, rest = expr end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Semicolon) end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Close_brace) end_at rest in
      Ok (Function { named; parameter; returns }, rest)
  | Lex.Name spelling ->
      let* found, rest = call end_at { spelling; at = token.Lex.at } rest in
      let* rest = expect (Lex.Punctuation Lex.Semicolon) end_at rest in
      Ok (Invoke found, rest)
  | Lex.Return | Lex.Integer _ | Lex.Punctuation _ -> Error (Unexpected token)

let run { Lex.tokens; end_at } =
  let rec go tokens acc =
    match tokens with
    | [] -> Ok (List.rev acc)
    | _ :: _ ->
        let* found, rest = statement end_at tokens in
        go rest (found :: acc)
  in
  match tokens with [] -> Error (Ended_early end_at) | _ :: _ -> go tokens []
