type position = Lex.position

let line_of { Lex.line; column = _ } = line
let column_of { Lex.line = _; column } = column
let line_column_text = Lex.line_column_text
let refused = Lex.refused
let refused_at = Lex.refused_at
type annotation = U8 | U32 | I32 | U64 | I64 | F64

let annotation_of = function
  | Lex.U8_word -> U8
  | Lex.U32_word -> U32
  | Lex.I32_word -> I32
  | Lex.U64_word -> U64
  | Lex.I64_word -> I64
  | Lex.F64_word -> F64

let word_of = function
  | U8 -> Lex.U8_word
  | U32 -> Lex.U32_word
  | I32 -> Lex.I32_word
  | U64 -> Lex.U64_word
  | I64 -> Lex.I64_word
  | F64 -> Lex.F64_word

module Magnitude : sig
  type t

  val of_lex : Lex.Magnitude.t -> t
  val bits : t -> Int64.t
end = struct
  type t = Int64.t

  let of_lex magnitude = Lex.Magnitude.bits magnitude
  let bits magnitude = magnitude
end

module F64 : sig
  type t

  val of_lex : Lex.F64.t -> t
  val bits : t -> Int64.t
end = struct
  type t = Int64.t

  let of_lex f = Lex.F64.bits f
  let bits f = f
end
let annotation_text annotation = Lex.type_word_text (word_of annotation)

type name = { spelling : string; at : position }

type operator = Add | Subtract | Multiply | Divide | Remainder
type relation = Less | Less_equal | Greater | Greater_equal | Equal | Not_equal

type call = { callee : name; arguments : expr list }
and operand =
  | Integer of { value : Magnitude.t; at : position }
  | F64_literal of { value : F64.t; at : position }
  | Negated of { at : position; operand : operand }
  | Variable of name
  | Call of call
  | Index of { array : name; index : arithmetic }
  | Length of name
  | Grouped of { at : position; grouped : expr }
and arithmetic = Operand of operand | Binary of { operator : operator; at : position; left : arithmetic; right : arithmetic }
and expr = Arithmetic of arithmetic | Choose of { condition : comparison; chosen : expr; otherwise : expr }
and comparison = Compare of relation * arithmetic * arithmetic

type step =
  | Assign of { target : name; value : expr }
  | Assign_index of { array : name; index : arithmetic; value : expr }
  | Push of { array : name; value : expr }
  | Invoke of call
  | Expect of { at : position; relation : relation; actual : arithmetic; expected : arithmetic }
  | If of { at : position; condition : comparison; chosen : step list; otherwise : step list }
  | Return of { at : position; value : expr }
  | Return_nothing of { at : position }

type typed = Scalar_typed of annotation | Array_typed of annotation
type parameter = { bound : name; takes : typed }
type gives = Gives of annotation | Gives_nothing

type scalar_binding = { at : position; bound : name; typed : annotation; init : expr }
type binding =
  | Scalar_binding of scalar_binding
  | Array_binding of { at : position; bound : name; element : annotation; elements : expr list }
type looped = Const_each of binding | Each of step

type statement =
  | Const of binding
  | Let of scalar_binding
  | Function of { named : name; parameters : parameter list; gives : gives; body : statement list }
  | Step of step
  | While of { at : position; condition : comparison; body : looped list }
  | Range of { counter : name; lo : arithmetic; hi : arithmetic; body : looped list }

type program = statement list
type refusal =
  | Unexpected of Lex.token
  | Ended_early of position
  | Untyped of name
  | Untyped_return of name
  | Array_of_arrays of position
  | Array_return of name
  | Array_alias of name
  | Array_literal_here of position
  | Array_let of name
  | Range_let of position
  | Range_only of position
  | Range_arguments of position
  | Empty_group of position
  | Unclosed_group of position
  | Unmatched_close of position
  | Negated_twice of position
  | Subtracts_negation of position

let refusal_text = function
  | Unexpected token -> refused_at (Printf.sprintf "`%s` is not expected here" (Lex.text token.Lex.kind)) token.Lex.at
  | Ended_early at -> refused_at "the program ends before it is complete" at
  | Untyped name -> refused_at (Printf.sprintf "`%s` has no type; for now kava requires one" name.spelling) name.at
  | Untyped_return name -> refused_at (Printf.sprintf "`%s` has no return type; for now kava requires one" name.spelling) name.at
  | Array_of_arrays at -> refused_at "an array of arrays: for now an array holds integers or f64s" at
  | Array_return name ->
      refused_at (Printf.sprintf "`%s` returns an array; for now a function returns an integer, an f64 or nothing" name.spelling) name.at
  | Array_alias name -> refused_at (Printf.sprintf "`%s` is an array; for now an array is bound only to a literal" name.spelling) name.at
  | Array_literal_here at -> refused_at "an array literal is only a const's value, for now" at
  | Array_let name ->
      refused_at (Printf.sprintf "`%s` is an array, which is never assigned again, so it is a const" name.spelling) name.at
  | Range_let at -> refused_at "a range's counter is const: write for (const i of range(lo, hi))" at
  | Range_only at -> refused_at "for takes only range(lo, hi)" at
  | Range_arguments at -> refused_at "range takes two arguments, lo and hi" at
  | Empty_group at -> refused_at "`()` groups nothing; parentheses hold an expression" at
  | Unclosed_group at -> refused_at "this `(` has no matching `)`" at
  | Unmatched_close at -> refused_at "this `)` has no matching `(`" at
  | Negated_twice at -> refused_at "a minus followed by a minus negates twice; write x, not - -x" at
  | Subtracts_negation at -> refused_at "a minus followed by a minus subtracts a negation; write x + y, not x - -y" at

let ( let* ) = Result.bind

let next end_at = function
  | [] -> Error (Ended_early end_at)
  | token :: rest -> Ok (token, rest)

let expect wanted end_at tokens =
  let* token, rest = next end_at tokens in
  if token.Lex.kind = wanted then Ok rest else Error (Unexpected token)

let precedence = function Add | Subtract -> 1 | Multiply | Divide | Remainder -> 2

type continuation =
  | Opens_call
  | Opens_index of Lex.token list
  | Selects of Lex.token list
  | Operates of operator * position * Lex.token list
  | Compares of relation * Lex.token list
  | Assigns of Lex.token list
  | Ends

let continuation = function
  | [] -> Ends
  | token :: rest -> (
      match token.Lex.kind with
      | Lex.Punctuation Lex.Open_paren -> Opens_call
      | Lex.Punctuation Lex.Plus -> Operates (Add, token.Lex.at, rest)
      | Lex.Punctuation Lex.Minus -> Operates (Subtract, token.Lex.at, rest)
      | Lex.Punctuation Lex.Star -> Operates (Multiply, token.Lex.at, rest)
      | Lex.Punctuation Lex.Slash -> Operates (Divide, token.Lex.at, rest)
      | Lex.Punctuation Lex.Percent -> Operates (Remainder, token.Lex.at, rest)
      | Lex.Punctuation Lex.Less -> Compares (Less, rest)
      | Lex.Punctuation Lex.Less_equal -> Compares (Less_equal, rest)
      | Lex.Punctuation Lex.Greater -> Compares (Greater, rest)
      | Lex.Punctuation Lex.Greater_equal -> Compares (Greater_equal, rest)
      | Lex.Punctuation Lex.Double_equal -> Compares (Equal, rest)
      | Lex.Punctuation Lex.Not_equal -> Compares (Not_equal, rest)
      | Lex.Punctuation Lex.Equals -> Assigns rest
      | Lex.Punctuation Lex.Open_bracket -> Opens_index rest
      | Lex.Punctuation Lex.Dot -> Selects rest
      | Lex.Punctuation
          (Lex.Question | Lex.Colon | Lex.Semicolon | Lex.Comma | Lex.Close_paren | Lex.Open_brace | Lex.Close_brace | Lex.Close_bracket)
      | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word) | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ ->
          Ends)

let bracket_at = function
  | [] -> None
  | token :: _ -> (
      match continuation [ token ] with
      | Opens_index _ -> Some token.Lex.at
      | Opens_call | Selects _ | Operates _ | Compares _ | Assigns _ | Ends -> None)

let name end_at tokens =
  let* token, rest = next end_at tokens in
  match token.Lex.kind with
  | Lex.Name spelling -> Ok ({ spelling; at = token.Lex.at }, rest)
  | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word) | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ ->
      Error (Unexpected token)

let listed end_at item tokens =
  let rec more acc tokens =
    let* found, rest = item tokens in
    let* token, after = next end_at rest in
    match token.Lex.kind with
    | Lex.Punctuation Lex.Comma -> more (found :: acc) after
    | Lex.Punctuation Lex.Close_paren -> Ok (List.rev (found :: acc), after)
    | Lex.Punctuation
        ( Lex.Equals | Lex.Plus | Lex.Minus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal | Lex.Greater
        | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Colon | Lex.Semicolon | Lex.Open_paren
        | Lex.Open_brace | Lex.Close_brace | Lex.Open_bracket | Lex.Close_bracket | Lex.Dot )
    | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void
    | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
    | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ ->
        Error (Unexpected token)
  in
  match tokens with
  | [] -> Error (Ended_early end_at)
  | token :: rest -> (
      match token.Lex.kind with
      | Lex.Punctuation Lex.Close_paren -> Ok ([], rest)
      | Lex.Punctuation
          ( Lex.Equals | Lex.Plus | Lex.Minus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal | Lex.Greater
          | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Colon | Lex.Semicolon | Lex.Comma
          | Lex.Open_paren | Lex.Open_brace | Lex.Close_brace | Lex.Open_bracket | Lex.Close_bracket | Lex.Dot )
      | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void
      | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
      | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ ->
          more [] tokens)

let negates = function next :: _ -> next.Lex.kind = Lex.Punctuation Lex.Minus | [] -> false

let rec operand end_at tokens =
  let* token, rest = next end_at tokens in
  match token.Lex.kind with
  | Lex.Integer value -> Ok (Integer { value = Magnitude.of_lex value; at = token.Lex.at }, rest)
  | Lex.F64_literal value -> Ok (F64_literal { value = F64.of_lex value; at = token.Lex.at }, rest)
  | Lex.Punctuation Lex.Minus ->
      if negates rest then Error (Negated_twice token.Lex.at)
      else
        let* negated, rest = operand end_at rest in
        Ok (Negated { at = token.Lex.at; operand = negated }, rest)
  | Lex.Name spelling -> (
      let named = { spelling; at = token.Lex.at } in
      match continuation rest with
      | Opens_call ->
          let* found, rest = call end_at named rest in
          Ok (Call found, rest)
      | Opens_index rest ->
          let* index, rest = arithmetic end_at rest in
          let* rest = expect (Lex.Punctuation Lex.Close_bracket) end_at rest in
          Ok (Index { array = named; index }, rest)
      | Selects rest -> (
          let* member, rest = next end_at rest in
          match member.Lex.kind with
          | Lex.Name "length" -> Ok (Length named, rest)
          | Lex.Name _ | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void
          | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
          | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ ->
              Error (Unexpected member))
      | Operates _ | Compares _ | Assigns _ | Ends -> Ok (Variable named, rest))
  | Lex.Punctuation Lex.Open_bracket -> Error (Array_literal_here token.Lex.at)
  | Lex.Punctuation Lex.Open_paren -> grouped end_at token.Lex.at rest
  | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
  | Lex.Punctuation
      ( Lex.Equals | Lex.Plus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal | Lex.Greater
      | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Colon | Lex.Semicolon | Lex.Comma
      | Lex.Close_paren | Lex.Open_brace | Lex.Close_brace | Lex.Close_bracket | Lex.Dot ) ->
      Error (Unexpected token)

and call end_at callee tokens =
  let* rest = expect (Lex.Punctuation Lex.Open_paren) end_at tokens in
  let* arguments, rest = listed end_at (expr end_at) rest in
  Ok ({ callee; arguments }, rest)

and arithmetic end_at tokens = climb end_at 1 tokens

and climb end_at least tokens =
  let rec more left tokens =
    match continuation tokens with
    | Operates (operator, at, after) ->
        let level = precedence operator in
        if level < least then Ok (left, tokens)
        else if operator = Subtract && negates after then Error (Subtracts_negation at)
        else
          let* right, rest = climb end_at (level + 1) after in
          more (Binary { operator; at; left; right }) rest
    | Opens_call | Opens_index _ | Selects _ | Compares _ | Assigns _ | Ends -> Ok (left, tokens)
  in
  let* first, rest = operand end_at tokens in
  more (Operand first) rest

and grouped end_at opened tokens =
  match tokens with
  | [] -> Error (Unclosed_group opened)
  | first :: _ -> (
      match first.Lex.kind with
      | Lex.Punctuation Lex.Close_paren -> Error (Empty_group opened)
      | Lex.Punctuation (Lex.Equals | Lex.Plus | Lex.Minus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal | Lex.Greater | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Colon | Lex.Semicolon | Lex.Comma | Lex.Open_paren | Lex.Open_brace | Lex.Close_brace | Lex.Open_bracket | Lex.Close_bracket | Lex.Dot)
      | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void
      | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
      | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ -> (
          let* inner, rest = expr end_at tokens in
          match rest with
          | [] -> Error (Unclosed_group opened)
          | token :: after -> (
              match token.Lex.kind with
              | Lex.Punctuation Lex.Close_paren -> Ok (Grouped { at = opened; grouped = inner }, after)
              | Lex.Punctuation (Lex.Equals | Lex.Plus | Lex.Minus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal | Lex.Greater | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Colon | Lex.Semicolon | Lex.Comma | Lex.Open_paren | Lex.Open_brace | Lex.Close_brace | Lex.Open_bracket | Lex.Close_bracket | Lex.Dot)
      | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void
      | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
      | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ ->
                  Error (Unclosed_group opened))))

and expr end_at tokens =
  let* left, rest = arithmetic end_at tokens in
  match continuation rest with
  | Opens_call | Opens_index _ | Selects _ | Operates _ | Assigns _ | Ends -> Ok (Arithmetic left, rest)
  | Compares (relation, rest) ->
      let* condition, rest = compared end_at relation left rest in
      let* rest = expect (Lex.Punctuation Lex.Question) end_at rest in
      let* chosen, rest = expr end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Colon) end_at rest in
      let* otherwise, rest = expr end_at rest in
      Ok (Choose { condition; chosen; otherwise }, rest)

and compared end_at relation left tokens =
  let* right, rest = arithmetic end_at tokens in
  Ok (Compare (relation, left, right), rest)

let comparison end_at tokens =
  let* left, rest = arithmetic end_at tokens in
  match continuation rest with
  | Compares (relation, rest) -> compared end_at relation left rest
  | Opens_call | Opens_index _ | Selects _ | Operates _ | Assigns _ | Ends -> (
      match rest with [] -> Error (Ended_early end_at) | token :: _ -> Error (Unexpected token))

let stray_close = function
  | [] -> None
  | token :: _ -> (
      match token.Lex.kind with
      | Lex.Punctuation Lex.Close_paren -> Some token.Lex.at
      | Lex.Punctuation (Lex.Equals | Lex.Plus | Lex.Minus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal | Lex.Greater | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Colon | Lex.Semicolon | Lex.Comma | Lex.Open_paren | Lex.Open_brace | Lex.Close_brace | Lex.Open_bracket | Lex.Close_bracket | Lex.Dot)
      | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void
      | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
      | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ -> None)

let expect_unless_stray wanted end_at tokens =
  match stray_close tokens with Some at -> Error (Unmatched_close at) | None -> expect wanted end_at tokens

let semicolon = expect_unless_stray (Lex.Punctuation Lex.Semicolon)
let opening_brace = expect_unless_stray (Lex.Punctuation Lex.Open_brace)

let annotation end_at tokens =
  let* token, rest = next end_at tokens in
  match token.Lex.kind with
  | Lex.Type word -> Ok (annotation_of word, rest)
  | Lex.Name _ | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void | Lex.Integer _ | Lex.F64_literal _
  | Lex.Punctuation
      ( Lex.Equals | Lex.Plus | Lex.Minus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal | Lex.Greater | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Colon | Lex.Semicolon | Lex.Comma
      | Lex.Open_paren | Lex.Close_paren | Lex.Open_brace | Lex.Close_brace | Lex.Open_bracket | Lex.Close_bracket | Lex.Dot ) ->
      Error (Unexpected token)

let held_type end_at tokens =
  let* annotation, rest = annotation end_at tokens in
  match expect (Lex.Punctuation Lex.Open_bracket) end_at rest with
  | Ok after -> (
      let* after = expect (Lex.Punctuation Lex.Close_bracket) end_at after in
      match bracket_at after with Some at -> Error (Array_of_arrays at) | None -> Ok (Array_typed annotation, after))
  | Error _ -> Ok (Scalar_typed annotation, rest)

let typed end_at untyped tokens =
  match tokens with
  | [] -> Error (Ended_early end_at)
  | token :: rest -> (
      match token.Lex.kind with
      | Lex.Punctuation Lex.Colon -> held_type end_at rest
      | Lex.Punctuation
          ( Lex.Equals | Lex.Plus | Lex.Minus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal | Lex.Greater | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Semicolon | Lex.Comma | Lex.Open_paren
          | Lex.Close_paren | Lex.Open_brace | Lex.Close_brace | Lex.Open_bracket | Lex.Close_bracket | Lex.Dot )
      | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word) | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ ->
          Error untyped)

let parameter end_at tokens =
  let* bound, rest = name end_at tokens in
  let* takes, rest = typed end_at (Untyped bound) rest in
  Ok ({ bound; takes }, rest)

let given end_at named tokens =
  match tokens with
  | [] -> Error (Ended_early end_at)
  | token :: rest -> (
      match token.Lex.kind with
      | Lex.Punctuation Lex.Colon -> (
          let* found, rest = next end_at rest in
          match found.Lex.kind with
          | Lex.Type word -> (
              match bracket_at rest with Some _ -> Error (Array_return named) | None -> Ok (Gives (annotation_of word), rest))
          | Lex.Void -> Ok (Gives_nothing, rest)
          | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _
          | Lex.Punctuation _ ->
              Error (Unexpected found))
      | Lex.Punctuation
          ( Lex.Equals | Lex.Plus | Lex.Minus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal | Lex.Greater
          | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Semicolon | Lex.Comma | Lex.Open_paren
          | Lex.Close_paren | Lex.Open_brace | Lex.Close_brace | Lex.Open_bracket | Lex.Close_bracket | Lex.Dot )
      | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void
      | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
      | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ ->
          Error (Untyped_return named))

let rec step end_at tokens =
  let* token, rest = next end_at tokens in
  match token.Lex.kind with
  | Lex.Name spelling -> (
      let named = { spelling; at = token.Lex.at } in
      match continuation rest with
      | Assigns rest ->
          let* value, rest = expr end_at rest in
          let* rest = semicolon end_at rest in
          Ok (Assign { target = named; value }, rest)
      | Opens_index rest ->
          let* index, rest = arithmetic end_at rest in
          let* rest = expect (Lex.Punctuation Lex.Close_bracket) end_at rest in
          let* rest = expect (Lex.Punctuation Lex.Equals) end_at rest in
          let* value, rest = expr end_at rest in
          let* rest = semicolon end_at rest in
          Ok (Assign_index { array = named; index; value }, rest)
      | Selects rest -> (
          let* member, rest = next end_at rest in
          match member.Lex.kind with
          | Lex.Name "push" ->
              let* rest = expect (Lex.Punctuation Lex.Open_paren) end_at rest in
              let* value, rest = expr end_at rest in
              let* rest = expect (Lex.Punctuation Lex.Close_paren) end_at rest in
              let* rest = semicolon end_at rest in
              Ok (Push { array = named; value }, rest)
          | Lex.Name _ | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void
          | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
          | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ ->
              Error (Unexpected member))
      | Opens_call | Operates _ | Compares _ | Ends ->
          let* found, rest = call end_at named rest in
          let* rest = semicolon end_at rest in
          Ok (Invoke found, rest))
  | Lex.Expect -> (
      let* found, rest = comparison end_at rest in
      let* rest = semicolon end_at rest in
      match found with
      | Compare (relation, actual, expected) -> Ok (Expect { at = token.Lex.at; relation; actual; expected }, rest))
  | Lex.If ->
      let* rest = expect (Lex.Punctuation Lex.Open_paren) end_at rest in
      let* condition, rest = comparison end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Close_paren) end_at rest in
      let* rest = opening_brace end_at rest in
      let* chosen, rest = steps end_at rest [] in
      let* otherwise, rest = alternative end_at rest in
      Ok (If { at = token.Lex.at; condition; chosen; otherwise }, rest)
  | Lex.Return -> (
      match stray_close rest with
      | Some at -> Error (Unmatched_close at)
      | None -> (
          match semicolon end_at rest with
          | Ok after -> Ok (Return_nothing { at = token.Lex.at }, after)
          | Error _ ->
              let* value, rest = expr end_at rest in
              let* rest = semicolon end_at rest in
              Ok (Return { at = token.Lex.at; value }, rest)))
  | Lex.Let | Lex.Const | Lex.Function | Lex.While | Lex.For | Lex.Of | Lex.Else | Lex.Void
  | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
  | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ ->
      Error (Unexpected token)

and alternative end_at tokens =
  match tokens with
  | [] -> Ok ([], tokens)
  | token :: rest -> (
      match token.Lex.kind with
      | Lex.Else -> (
          let* after, inside = next end_at rest in
          match after.Lex.kind with
          | Lex.If ->
              let* found, rest = step end_at rest in
              Ok ([ found ], rest)
          | Lex.Punctuation Lex.Open_brace -> steps end_at inside []
          | Lex.Punctuation
              ( Lex.Equals | Lex.Plus | Lex.Minus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal
              | Lex.Greater | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Colon
              | Lex.Semicolon | Lex.Comma | Lex.Open_paren | Lex.Close_paren | Lex.Close_brace | Lex.Open_bracket | Lex.Close_bracket | Lex.Dot )
          | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.Else | Lex.Expect | Lex.Void
          | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
          | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ ->
              Error (Unexpected after))
      | Lex.Punctuation
          ( Lex.Equals | Lex.Plus | Lex.Minus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal
          | Lex.Greater | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Colon
          | Lex.Semicolon | Lex.Comma | Lex.Open_paren | Lex.Close_paren | Lex.Open_brace | Lex.Close_brace | Lex.Open_bracket | Lex.Close_bracket | Lex.Dot )
      | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Expect | Lex.Void
      | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
      | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ ->
          Ok ([], tokens))

and steps end_at tokens acc =
  match tokens with
  | [] -> Error (Ended_early end_at)
  | token :: rest -> (
      match token.Lex.kind with
      | Lex.Punctuation Lex.Close_brace -> (
          match acc with [] -> Error (Unexpected token) | _ :: _ -> Ok (List.rev acc, rest))
      | Lex.Punctuation
          ( Lex.Equals | Lex.Plus | Lex.Minus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal | Lex.Greater | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Colon | Lex.Semicolon | Lex.Comma
          | Lex.Open_paren | Lex.Close_paren | Lex.Open_brace | Lex.Open_bracket | Lex.Close_bracket | Lex.Dot )
      | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word) | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ ->
          let* found, rest = step end_at tokens in
          steps end_at rest (found :: acc))

let items end_at tokens =
  let rec more acc tokens =
    let* token, after = next end_at tokens in
    match token.Lex.kind with
    | Lex.Punctuation Lex.Comma ->
        let* found, rest = expr end_at after in
        more (found :: acc) rest
    | Lex.Punctuation Lex.Close_bracket -> Ok (List.rev acc, after)
    | Lex.Punctuation
        ( Lex.Equals | Lex.Plus | Lex.Minus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal | Lex.Greater
        | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Colon | Lex.Semicolon | Lex.Open_paren
        | Lex.Close_paren | Lex.Open_brace | Lex.Close_brace | Lex.Open_bracket | Lex.Dot )
    | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void
    | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
    | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ ->
        Error (Unexpected token)
  in
  match tokens with
  | [] -> Error (Ended_early end_at)
  | token :: after -> (
      match token.Lex.kind with
      | Lex.Punctuation Lex.Close_bracket -> Ok ([], after)
      | Lex.Punctuation
          ( Lex.Equals | Lex.Plus | Lex.Minus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal | Lex.Greater
          | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Colon | Lex.Semicolon | Lex.Comma
          | Lex.Open_paren | Lex.Close_paren | Lex.Open_brace | Lex.Close_brace | Lex.Open_bracket | Lex.Dot )
      | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void
          | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
          | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ ->
          let* first, rest = expr end_at tokens in
          let* others, rest = more [] rest in
          Ok (first :: others, rest))

let scalar_binding end_at at bound annotation tokens =
  let* rest = expect (Lex.Punctuation Lex.Equals) end_at tokens in
  let* init, rest = expr end_at rest in
  let* rest = semicolon end_at rest in
  Ok ({ at; bound; typed = annotation; init }, rest)

let binding end_at at tokens =
  let* bound, rest = name end_at tokens in
  let* typed, rest = typed end_at (Untyped bound) rest in
  match typed with
  | Scalar_typed annotation ->
      let* found, rest = scalar_binding end_at at bound annotation rest in
      Ok (Scalar_binding found, rest)
  | Array_typed element -> (
      let* rest = expect (Lex.Punctuation Lex.Equals) end_at rest in
      match bracket_at rest with
      | None -> Error (Array_alias bound)
      | Some _ ->
          let* rest = expect (Lex.Punctuation Lex.Open_bracket) end_at rest in
          let* elements, rest = items end_at rest in
          let* rest = semicolon end_at rest in
          Ok (Array_binding { at; bound; element; elements }, rest))

let let_binding end_at at tokens =
  let* bound, rest = name end_at tokens in
  let* typed, rest = typed end_at (Untyped bound) rest in
  match typed with
  | Scalar_typed annotation -> scalar_binding end_at at bound annotation rest
  | Array_typed _ -> Error (Array_let bound)

let rec looped end_at tokens acc =
  match tokens with
  | [] -> Error (Ended_early end_at)
  | token :: rest -> (
      match token.Lex.kind with
      | Lex.Punctuation Lex.Close_brace -> (
          match acc with [] -> Error (Unexpected token) | _ :: _ -> Ok (List.rev acc, rest))
      | Lex.Const ->
          let* found, rest = binding end_at token.Lex.at rest in
          looped end_at rest (Const_each found :: acc)
      | Lex.Punctuation
          ( Lex.Equals | Lex.Plus | Lex.Minus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal | Lex.Greater
          | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Colon | Lex.Semicolon | Lex.Comma
          | Lex.Open_paren | Lex.Close_paren | Lex.Open_brace | Lex.Open_bracket | Lex.Close_bracket | Lex.Dot )
      | Lex.Let | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void
      | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
      | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ ->
          let* found, rest = step end_at tokens in
          looped end_at rest (Each found :: acc))

let range end_at tokens =
  let* token, rest = next end_at tokens in
  let only = Error (Range_only token.Lex.at) in
  match token.Lex.kind with
  | Lex.Name "range" -> (
      match expect (Lex.Punctuation Lex.Open_paren) end_at rest with
      | Error _ -> only
      | Ok rest -> (
          let* bounds, rest = listed end_at (arithmetic end_at) rest in
          match bounds with
          | [ lo; hi ] -> Ok (lo, hi, rest)
          | [] | [ _ ] | _ :: _ :: _ :: _ -> Error (Range_arguments token.Lex.at)))
  | Lex.Name _ | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else
  | Lex.Expect | Lex.Void
  | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
  | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ ->
      only

let rec statement end_at tokens =
  let* token, rest = next end_at tokens in
  match token.Lex.kind with
  | Lex.Let ->
      let* found, rest = let_binding end_at token.Lex.at rest in
      Ok (Let found, rest)
  | Lex.Const ->
      let* found, rest = binding end_at token.Lex.at rest in
      Ok (Const found, rest)
  | Lex.Function ->
      let* named, rest = name end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Open_paren) end_at rest in
      let* parameters, rest = listed end_at (parameter end_at) rest in
      let* gives, rest = given end_at named rest in
      let* rest = expect (Lex.Punctuation Lex.Open_brace) end_at rest in
      let* body, rest = block end_at rest [] in
      Ok (Function { named; parameters; gives; body }, rest)
  | Lex.While ->
      let* rest = expect (Lex.Punctuation Lex.Open_paren) end_at rest in
      let* condition, rest = comparison end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Close_paren) end_at rest in
      let* rest = opening_brace end_at rest in
      let* body, rest = looped end_at rest [] in
      Ok (While { at = token.Lex.at; condition; body }, rest)
  | Lex.For ->
      let* rest = expect (Lex.Punctuation Lex.Open_paren) end_at rest in
      let* word, rest = next end_at rest in
      let* () =
        match word.Lex.kind with
        | Lex.Const -> Ok ()
        | Lex.Let -> Error (Range_let word.Lex.at)
        | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void
        | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
        | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ ->
            Error (Unexpected word)
      in
      let* counter, rest = name end_at rest in
      let* rest = expect Lex.Of end_at rest in
      let* lo, hi, rest = range end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Close_paren) end_at rest in
      let* rest = opening_brace end_at rest in
      let* body, rest = looped end_at rest [] in
      Ok (Range { counter; lo; hi; body }, rest)
  | Lex.Name _ | Lex.Expect | Lex.Void | Lex.If | Lex.Return ->
      let* found, rest = step end_at tokens in
      Ok (Step found, rest)
  | Lex.Of | Lex.Else | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word) | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ -> Error (Unexpected token)

and block end_at tokens acc =
  let more () =
    let* found, rest = statement end_at tokens in
    block end_at rest (found :: acc)
  in
  match tokens with
  | [] -> more ()
  | token :: rest -> (
      match token.Lex.kind with
      | Lex.Punctuation Lex.Close_brace -> Ok (List.rev acc, rest)
      | Lex.Punctuation
          ( Lex.Equals | Lex.Plus | Lex.Minus | Lex.Star | Lex.Slash | Lex.Percent | Lex.Less | Lex.Less_equal | Lex.Greater
          | Lex.Greater_equal | Lex.Double_equal | Lex.Not_equal | Lex.Question | Lex.Colon | Lex.Semicolon | Lex.Comma
          | Lex.Open_paren | Lex.Close_paren | Lex.Open_brace | Lex.Open_bracket | Lex.Close_bracket | Lex.Dot )
      | Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else | Lex.Expect | Lex.Void
      | Lex.Type (Lex.U8_word | Lex.U32_word | Lex.I32_word | Lex.U64_word | Lex.I64_word | Lex.F64_word)
      | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ ->
          more ())

let run { Lex.tokens; end_at } =
  let rec go tokens acc =
    match tokens with
    | [] -> Ok (List.rev acc)
    | _ :: _ ->
        let* found, rest = statement end_at tokens in
        go rest (found :: acc)
  in
  match tokens with [] -> Error (Ended_early end_at) | _ :: _ -> go tokens []
