type name = { spelling : string; at : Lex.position }
type operand = Integer of Int64.t | Variable of name
type expr = Operand of operand | Add of expr * operand

type statement =
  | Let of { bound : name; init : expr }
  | Call of { callee : name; argument : expr }

type program = statement list
type refusal = Unexpected of Lex.token | Ended_early of Lex.position

let ( let* ) = Result.bind

let next end_at = function
  | [] -> Error (Ended_early end_at)
  | token :: rest -> Ok (token, rest)

let punctuation wanted end_at tokens =
  let* token, rest = next end_at tokens in
  match token.Lex.kind with
  | Lex.Punctuation found -> if found = wanted then Ok rest else Error (Unexpected token)
  | Lex.Let | Lex.Name _ | Lex.Integer _ -> Error (Unexpected token)

let name end_at tokens =
  let* token, rest = next end_at tokens in
  match token.Lex.kind with
  | Lex.Name spelling -> Ok ({ spelling; at = token.Lex.at }, rest)
  | Lex.Let | Lex.Integer _ | Lex.Punctuation _ -> Error (Unexpected token)

let operand end_at tokens =
  let* token, rest = next end_at tokens in
  match token.Lex.kind with
  | Lex.Integer n -> Ok (Integer n, rest)
  | Lex.Name spelling -> Ok (Variable { spelling; at = token.Lex.at }, rest)
  | Lex.Let | Lex.Punctuation _ -> Error (Unexpected token)

let expr end_at tokens =
  let rec more left tokens =
    match tokens with
    | [] -> Ok (left, tokens)
    | token :: rest -> (
        match token.Lex.kind with
        | Lex.Punctuation Lex.Plus ->
            let* right, rest = operand end_at rest in
            more (Add (left, right)) rest
        | Lex.Punctuation (Lex.Equals | Lex.Semicolon | Lex.Open_paren | Lex.Close_paren)
        | Lex.Let | Lex.Name _ | Lex.Integer _ ->
            Ok (left, tokens))
  in
  let* first, rest = operand end_at tokens in
  more (Operand first) rest

let statement end_at tokens =
  let* token, rest = next end_at tokens in
  match token.Lex.kind with
  | Lex.Let ->
      let* bound, rest = name end_at rest in
      let* rest = punctuation Lex.Equals end_at rest in
      let* init, rest = expr end_at rest in
      Ok (Let { bound; init }, rest)
  | Lex.Name spelling ->
      let callee = { spelling; at = token.Lex.at } in
      let* rest = punctuation Lex.Open_paren end_at rest in
      let* argument, rest = expr end_at rest in
      let* rest = punctuation Lex.Close_paren end_at rest in
      Ok (Call { callee; argument }, rest)
  | Lex.Integer _ | Lex.Punctuation _ -> Error (Unexpected token)

let run { Lex.tokens; end_at } =
  let rec go tokens acc =
    let* found, rest = statement end_at tokens in
    match rest with
    | [] -> Ok (List.rev (found :: acc))
    | token :: after -> (
        match token.Lex.kind with
        | Lex.Punctuation Lex.Semicolon -> go after (found :: acc)
        | Lex.Punctuation (Lex.Equals | Lex.Plus | Lex.Open_paren | Lex.Close_paren)
        | Lex.Let | Lex.Name _ | Lex.Integer _ ->
            Error (Unexpected token))
  in
  go tokens []
