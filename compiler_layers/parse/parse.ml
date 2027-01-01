type position = Lex.position

let line_of { Lex.line; column = _ } = line
let column_of { Lex.line = _; column } = column
let line_column_text = Lex.line_column_text
let refused = Lex.refused
let refused_at = Lex.refused_at
let return_text = Lex.keyword_text Lex.Return

type jump = Break | Continue

let jump_text = function Break -> Lex.keyword_text Lex.Break | Continue -> Lex.keyword_text Lex.Continue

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
and expr = Arithmetic of arithmetic | Choose of { condition : condition; chosen : expr; otherwise : expr }
and comparison = Compare of relation * arithmetic * arithmetic

and condition =
  | Compared of { at : position; compared : comparison }
  | And of { at : position; left : condition; right : condition }
  | Or of { at : position; left : condition; right : condition }
  | Not of { at : position; negated : condition }

type typed = Scalar_typed of annotation | Array_typed of annotation
type parameter = { bound : name; takes : typed }
type gives = Gives of annotation | Gives_nothing

type scalar_binding = { at : position; bound : name; typed : annotation; init : expr }
type binding =
  | Scalar_binding of scalar_binding
  | Array_binding of { at : position; bound : name; element : annotation; elements : expr list }

type step =
  | Assign of { target : name; value : expr }
  | Assign_index of { array : name; index : arithmetic; value : expr }
  | Push of { array : name; value : expr }
  | Invoke of call
  | Expect of { at : position; relation : relation; actual : arithmetic; expected : arithmetic }
  | If of { at : position; condition : condition; chosen : step list; otherwise : step list }
  | Return of { at : position; value : expr }
  | Return_nothing of { at : position }
  | Jump of { at : position; jump : jump }
  | Loop of loop
and nested = Nested_const of binding | Nested_step of step
and loop =
  | While of { at : position; condition : condition; body : nested list }
  | Range of { counter : name; lo : arithmetic; hi : arithmetic; body : nested list }

type statement =
  | Const of binding
  | Let of scalar_binding
  | Function of { named : name; parameters : parameter list; gives : gives; body : statement list }
  | Step of step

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
  | Condition_as_value of position
  | Value_as_condition of position
  | Not_twice of position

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
  | Condition_as_value at -> refused_at "expected a numeric expression" at
  | Value_as_condition at -> refused_at "expected a boolean condition" at
  | Not_twice at -> refused_at "double `not` (`not not x`) is not allowed; write `x`" at

let ( let* ) = Result.bind

let next end_at = function
  | [] -> Error (Ended_early end_at)
  | token :: rest -> Ok (token, rest)

let expect wanted end_at tokens =
  let* token, rest = next end_at tokens in
  if token.Lex.kind = wanted then Ok rest else Error (Unexpected token)

let precedence = function Add | Subtract -> 1 | Multiply | Divide | Remainder -> 2

type group = Paren | Bracket | Brace
type connective = Conjunction | Disjunction | Negation

type role =
  | Opening of group
  | Closing of group
  | Separator
  | Annotation
  | Operator of operator
  | Relation of relation
  | Assignment
  | Selection
  | Connective of connective
  | Question_mark
  | Plain

let role = function
  | Lex.Punctuation Lex.Open_paren -> Opening Paren
  | Lex.Punctuation Lex.Open_bracket -> Opening Bracket
  | Lex.Punctuation Lex.Open_brace -> Opening Brace
  | Lex.Punctuation Lex.Close_paren -> Closing Paren
  | Lex.Punctuation Lex.Close_bracket -> Closing Bracket
  | Lex.Punctuation Lex.Close_brace -> Closing Brace
  | Lex.Punctuation Lex.Comma -> Separator
  | Lex.Punctuation Lex.Colon -> Annotation
  | Lex.Punctuation Lex.Plus -> Operator Add
  | Lex.Punctuation Lex.Minus -> Operator Subtract
  | Lex.Punctuation Lex.Star -> Operator Multiply
  | Lex.Punctuation Lex.Slash -> Operator Divide
  | Lex.Punctuation Lex.Percent -> Operator Remainder
  | Lex.Punctuation Lex.Less -> Relation Less
  | Lex.Punctuation Lex.Less_equal -> Relation Less_equal
  | Lex.Punctuation Lex.Greater -> Relation Greater
  | Lex.Punctuation Lex.Greater_equal -> Relation Greater_equal
  | Lex.Punctuation Lex.Double_equal -> Relation Equal
  | Lex.Punctuation Lex.Not_equal -> Relation Not_equal
  | Lex.Punctuation Lex.Equals -> Assignment
  | Lex.Punctuation Lex.Dot -> Selection
  | Lex.Punctuation Lex.Question -> Question_mark
  | Lex.Keyword Lex.And -> Connective Conjunction
  | Lex.Keyword Lex.Or -> Connective Disjunction
  | Lex.Keyword Lex.Not -> Connective Negation
  | Lex.Punctuation Lex.Semicolon
  | Lex.Keyword
      ( Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.Break | Lex.Continue | Lex.While | Lex.For | Lex.Of | Lex.If
      | Lex.Else | Lex.Expect | Lex.Void )
  | Lex.Type _ | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ ->
      Plain

type continuation =
  | Opens_call
  | Opens_index of Lex.token list
  | Selects of Lex.token list
  | Operates of operator * position * Lex.token list
  | Compares of relation * position * Lex.token list
  | Assigns of Lex.token list
  | Ends

let continuation = function
  | [] -> Ends
  | token :: rest -> (
      match role token.Lex.kind with
      | Opening Paren -> Opens_call
      | Opening Bracket -> Opens_index rest
      | Selection -> Selects rest
      | Operator operator -> Operates (operator, token.Lex.at, rest)
      | Relation relation -> Compares (relation, token.Lex.at, rest)
      | Assignment -> Assigns rest
      | Opening Brace | Closing _ | Separator | Annotation | Connective _ | Question_mark | Plain -> Ends)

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
  | Lex.Keyword _ | Lex.Type _ | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ ->
      Error (Unexpected token)

let listed end_at item tokens =
  let rec more acc tokens =
    let* found, rest = item tokens in
    let* token, after = next end_at rest in
    match role token.Lex.kind with
    | Separator -> more (found :: acc) after
    | Closing Paren -> Ok (List.rev (found :: acc), after)
    | Closing (Bracket | Brace) | Opening _ | Annotation | Operator _ | Relation _ | Assignment | Selection | Connective _
    | Question_mark | Plain ->
        Error (Unexpected token)
  in
  match tokens with
  | [] -> Error (Ended_early end_at)
  | token :: rest -> (
      match role token.Lex.kind with
      | Closing Paren -> Ok ([], rest)
      | Closing (Bracket | Brace) | Opening _ | Separator | Annotation | Operator _ | Relation _ | Assignment | Selection
      | Connective _ | Question_mark | Plain ->
          more [] tokens)

let negates = function next :: _ -> next.Lex.kind = Lex.Punctuation Lex.Minus | [] -> false

type value_or_condition = Value of arithmetic | Condition of condition
type chosen = Ternary of expr | Plain_side of value_or_condition

let top_at = function
  | Compared { at; compared = _ } | And { at; left = _; right = _ } | Or { at; left = _; right = _ } | Not { at; negated = _ } -> at

let operand_start = function
  | Integer { value = _; at } | F64_literal { value = _; at } | Negated { at; operand = _ } | Grouped { at; grouped = _ } -> at
  | Variable name | Length name -> name.at
  | Call { callee; arguments = _ } -> callee.at
  | Index { array; index = _ } -> array.at

let rec arithmetic_start = function
  | Operand operand -> operand_start operand
  | Binary { operator = _; at = _; left; right = _ } -> arithmetic_start left

let rec condition_start = function
  | Compared { at = _; compared = Compare (_, left, _) } -> arithmetic_start left
  | And { at = _; left; right = _ } | Or { at = _; left; right = _ } -> condition_start left
  | Not { at; negated = _ } -> at

let expr_start = function
  | Arithmetic arithmetic -> arithmetic_start arithmetic
  | Choose { condition; chosen = _; otherwise = _ } -> condition_start condition

let as_condition = function Condition condition -> Ok condition | Value value -> Error (Value_as_condition (arithmetic_start value))

let rec operand end_at tokens =
  let* token, rest = next end_at tokens in
  match token.Lex.kind with
  | Lex.Integer value -> Ok (Integer { value = Magnitude.of_lex value; at = token.Lex.at }, rest)
  | Lex.F64_literal value -> Ok (F64_literal { value = F64.of_lex value; at = token.Lex.at }, rest)
  | Lex.Name spelling -> (
      let named = { spelling; at = token.Lex.at } in
      match continuation rest with
      | Opens_call ->
          let* found, rest = call end_at named rest in
          Ok (Call found, rest)
      | Opens_index rest ->
          let* index, rest = numeric end_at rest in
          let* rest = expect (Lex.Punctuation Lex.Close_bracket) end_at rest in
          Ok (Index { array = named; index }, rest)
      | Selects rest -> (
          let* member, rest = next end_at rest in
          match member.Lex.kind with
          | Lex.Name "length" -> Ok (Length named, rest)
          | Lex.Name _ | Lex.Keyword _ | Lex.Type _ | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ ->
              Error (Unexpected member))
      | Operates _ | Compares _ | Assigns _ | Ends -> Ok (Variable named, rest))
  | Lex.Keyword _ | Lex.Type _ | Lex.Punctuation _ -> (
      match role token.Lex.kind with
      | Operator Subtract ->
          if negates rest then Error (Negated_twice token.Lex.at)
          else
            let* negated, rest = operand end_at rest in
            Ok (Negated { at = token.Lex.at; operand = negated }, rest)
      | Opening Bracket -> Error (Array_literal_here token.Lex.at)
      | Opening Paren -> grouped end_at token.Lex.at rest
      | Operator (Add | Multiply | Divide | Remainder) | Opening Brace | Closing _ | Separator | Annotation | Relation _
      | Assignment | Selection | Connective _ | Question_mark | Plain ->
          Error (Unexpected token))

and call end_at callee tokens =
  let* rest = expect (Lex.Punctuation Lex.Open_paren) end_at tokens in
  let* arguments, rest = listed end_at (expr end_at) rest in
  Ok ({ callee; arguments }, rest)

and arithmetic end_at tokens = climb end_at 1 tokens

and climb end_at least tokens =
  let* first, rest = operand end_at tokens in
  climb_from end_at least (Operand first) rest

and climb_from end_at least left tokens =
  match continuation tokens with
  | Operates (operator, at, after) ->
      let level = precedence operator in
      if level < least then Ok (left, tokens)
      else if operator = Subtract && negates after then Error (Subtracts_negation at)
      else
        let* right, rest = climb end_at (level + 1) after in
        climb_from end_at least (Binary { operator; at; left; right }) rest
  | Opens_call | Opens_index _ | Selects _ | Compares _ | Assigns _ | Ends -> Ok (left, tokens)

and grouped end_at opened tokens =
  let* inner, rest = group_contents end_at opened tokens in
  match inner with
  | Ternary grouped -> Ok (Grouped { at = opened; grouped }, rest)
  | Plain_side (Value grouped) -> Ok (Grouped { at = opened; grouped = Arithmetic grouped }, rest)
  | Plain_side (Condition condition) -> Error (Condition_as_value (top_at condition))

and group_contents end_at opened tokens =
  match tokens with
  | [] -> Error (Unclosed_group opened)
  | first :: _ -> (
      match role first.Lex.kind with
      | Closing Paren -> Error (Empty_group opened)
      | Closing (Bracket | Brace) | Opening _ | Separator | Annotation | Operator _ | Relation _ | Assignment | Selection | Connective _
      | Question_mark | Plain -> (
          let* inner, rest = choice end_at tokens in
          match rest with
          | [] -> Error (Unclosed_group opened)
          | token :: after -> (
              match role token.Lex.kind with
              | Closing Paren -> Ok (inner, after)
              | Closing (Bracket | Brace) | Opening _ | Separator | Annotation | Operator _ | Relation _ | Assignment | Selection
              | Connective _ | Question_mark | Plain ->
                  Error (Unclosed_group opened))))

and expr end_at tokens =
  let* found, rest = choice end_at tokens in
  match found with
  | Ternary value -> Ok (value, rest)
  | Plain_side (Value value) -> Ok (Arithmetic value, rest)
  | Plain_side (Condition condition) -> Error (Condition_as_value (top_at condition))

and numeric end_at tokens =
  let* found, rest = disjunction end_at tokens in
  match found with Value value -> Ok (value, rest) | Condition condition -> Error (Condition_as_value (top_at condition))

and choice end_at tokens =
  let* found, rest = disjunction end_at tokens in
  match rest with
  | [] -> Ok (Plain_side found, rest)
  | token :: after -> (
      match role token.Lex.kind with
      | Question_mark ->
          let* condition = as_condition found in
          let* chosen, after = expr end_at after in
          let* after = expect (Lex.Punctuation Lex.Colon) end_at after in
          let* otherwise, after = expr end_at after in
          Ok (Ternary (Choose { condition; chosen; otherwise }), after)
      | Opening _ | Closing _ | Separator | Annotation | Operator _ | Relation _ | Assignment | Selection | Connective _ | Plain ->
          Ok (Plain_side found, rest))

and disjunction end_at tokens =
  let* first, rest = conjunction end_at tokens in
  let rec more left tokens =
    match tokens with
    | [] -> Ok (left, tokens)
    | token :: after -> (
        match role token.Lex.kind with
        | Connective Disjunction ->
            let* left = as_condition left in
            let* right, rest = conjunction end_at after in
            let* right = as_condition right in
            more (Condition (Or { at = token.Lex.at; left; right })) rest
        | Opening _ | Closing _ | Separator | Annotation | Operator _ | Relation _ | Assignment | Selection
        | Connective (Conjunction | Negation)
        | Question_mark | Plain ->
            Ok (left, tokens))
  in
  more first rest

and conjunction end_at tokens =
  let* first, rest = negation end_at tokens in
  let rec more left tokens =
    match tokens with
    | [] -> Ok (left, tokens)
    | token :: after -> (
        match role token.Lex.kind with
        | Connective Conjunction ->
            let* left = as_condition left in
            let* right, rest = negation end_at after in
            let* right = as_condition right in
            more (Condition (And { at = token.Lex.at; left; right })) rest
        | Opening _ | Closing _ | Separator | Annotation | Operator _ | Relation _ | Assignment | Selection
        | Connective (Disjunction | Negation)
        | Question_mark | Plain ->
            Ok (left, tokens))
  in
  more first rest

and negation end_at tokens =
  match tokens with
  | [] -> compared end_at tokens
  | token :: after -> (
      match role token.Lex.kind with
      | Connective Negation ->
          let* () = not_again after in
          let* found, rest = negation end_at after in
          let* negated = as_condition found in
          Ok (Condition (Not { at = token.Lex.at; negated }), rest)
      | Opening _ | Closing _ | Separator | Annotation | Operator _ | Relation _ | Assignment | Selection
      | Connective (Conjunction | Disjunction)
      | Question_mark | Plain ->
          compared end_at tokens)

and not_again = function
  | [] -> Ok ()
  | token :: _ -> (
      match role token.Lex.kind with
      | Connective Negation -> Error (Not_twice token.Lex.at)
      | Opening _ | Closing _ | Separator | Annotation | Operator _ | Relation _ | Assignment | Selection
      | Connective (Conjunction | Disjunction)
      | Question_mark | Plain ->
          Ok ())

and compared end_at tokens =
  let* found, rest = primary end_at tokens in
  match (found, continuation rest) with
  | Value left, Compares (relation, at, after) ->
      let* right, rest = arithmetic end_at after in
      Ok (Condition (Compared { at; compared = Compare (relation, left, right) }), rest)
  | Condition condition, (Compares _ | Operates _) -> Error (Condition_as_value (top_at condition))
  | (Value _ | Condition _), (Opens_call | Opens_index _ | Selects _ | Assigns _ | Ends) | Value _, Operates _ -> Ok (found, rest)

and primary end_at tokens =
  match tokens with
  | [] ->
      let* value, rest = arithmetic end_at tokens in
      Ok (Value value, rest)
  | token :: after -> (
      match role token.Lex.kind with
      | Opening Paren -> (
          let* inner, rest = group_contents end_at token.Lex.at after in
          let continued grouped =
            let* value, rest = climb_from end_at 1 (Operand (Grouped { at = token.Lex.at; grouped })) rest in
            Ok (Value value, rest)
          in
          match inner with
          | Plain_side (Condition _ as found) -> Ok (found, rest)
          | Plain_side (Value value) -> continued (Arithmetic value)
          | Ternary value -> continued value)
      | Opening (Bracket | Brace) | Closing _ | Separator | Annotation | Operator _ | Relation _ | Assignment | Selection | Connective _
      | Question_mark | Plain ->
          let* value, rest = arithmetic end_at tokens in
          Ok (Value value, rest))

let condition end_at tokens =
  let* found, rest = choice end_at tokens in
  match found with
  | Ternary value -> Error (Value_as_condition (expr_start value))
  | Plain_side side ->
      let* found = as_condition side in
      Ok (found, rest)

let comparison end_at tokens =
  let* left, rest = arithmetic end_at tokens in
  match continuation rest with
  | Compares (relation, _, rest) ->
      let* right, rest = arithmetic end_at rest in
      Ok (Compare (relation, left, right), rest)
  | Opens_call | Opens_index _ | Selects _ | Operates _ | Assigns _ | Ends -> (
      match rest with [] -> Error (Ended_early end_at) | token :: _ -> Error (Unexpected token))

let stray_close = function
  | [] -> None
  | token :: _ -> (
      match role token.Lex.kind with
      | Closing Paren -> Some token.Lex.at
      | Closing (Bracket | Brace) | Opening _ | Separator | Annotation | Operator _ | Relation _ | Assignment | Selection
      | Connective _ | Question_mark | Plain ->
          None)

let expect_unless_stray wanted end_at tokens =
  match stray_close tokens with Some at -> Error (Unmatched_close at) | None -> expect wanted end_at tokens

let semicolon = expect_unless_stray (Lex.Punctuation Lex.Semicolon)
let opening_brace = expect_unless_stray (Lex.Punctuation Lex.Open_brace)

let annotation end_at tokens =
  let* token, rest = next end_at tokens in
  match token.Lex.kind with
  | Lex.Type word -> Ok (annotation_of word, rest)
  | Lex.Name _ | Lex.Keyword _ | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ ->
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
      match role token.Lex.kind with
      | Annotation -> held_type end_at rest
      | Opening _ | Closing _ | Separator | Operator _ | Relation _ | Assignment | Selection | Connective _ | Question_mark
      | Plain -> Error untyped)

let parameter end_at tokens =
  let* bound, rest = name end_at tokens in
  let* takes, rest = typed end_at (Untyped bound) rest in
  Ok ({ bound; takes }, rest)

let given end_at named tokens =
  match tokens with
  | [] -> Error (Ended_early end_at)
  | token :: rest -> (
      match role token.Lex.kind with
      | Annotation -> (
          let* found, rest = next end_at rest in
          match found.Lex.kind with
          | Lex.Type word -> (
              match bracket_at rest with Some _ -> Error (Array_return named) | None -> Ok (Gives (annotation_of word), rest))
          | Lex.Keyword Lex.Void -> Ok (Gives_nothing, rest)
          | Lex.Keyword
              ( Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.Break | Lex.Continue | Lex.While | Lex.For | Lex.Of
              | Lex.If | Lex.Else | Lex.Expect | Lex.And | Lex.Or | Lex.Not )
          | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ ->
              Error (Unexpected found))
      | Opening _ | Closing _ | Separator | Operator _ | Relation _ | Assignment | Selection | Connective _ | Question_mark | Plain ->
          Error (Untyped_return named))

let items end_at tokens =
  let rec more acc tokens =
    let* token, after = next end_at tokens in
    match role token.Lex.kind with
    | Separator ->
        let* found, rest = expr end_at after in
        more (found :: acc) rest
    | Closing Bracket -> Ok (List.rev acc, after)
    | Closing (Paren | Brace) | Opening _ | Annotation | Operator _ | Relation _ | Assignment | Selection | Connective _
    | Question_mark | Plain ->
        Error (Unexpected token)
  in
  match tokens with
  | [] -> Error (Ended_early end_at)
  | token :: after -> (
      match role token.Lex.kind with
      | Closing Bracket -> Ok ([], after)
      | Closing (Paren | Brace) | Opening _ | Separator | Annotation | Operator _ | Relation _ | Assignment | Selection
      | Connective _ | Question_mark | Plain ->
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

let range end_at tokens =
  let* token, rest = next end_at tokens in
  let only = Error (Range_only token.Lex.at) in
  match token.Lex.kind with
  | Lex.Name "range" -> (
      match expect (Lex.Punctuation Lex.Open_paren) end_at rest with
      | Error _ -> only
      | Ok rest -> (
          let* bounds, rest = listed end_at (numeric end_at) rest in
          match bounds with
          | [ lo; hi ] -> Ok (lo, hi, rest)
          | [] | [ _ ] | _ :: _ :: _ :: _ -> Error (Range_arguments token.Lex.at)))
  | Lex.Name _ | Lex.Keyword _ | Lex.Type _ | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ ->
      only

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
          let* index, rest = numeric end_at rest in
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
          | Lex.Name _ | Lex.Keyword _ | Lex.Type _ | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ ->
              Error (Unexpected member))
      | Opens_call | Operates _ | Compares _ | Ends ->
          let* found, rest = call end_at named rest in
          let* rest = semicolon end_at rest in
          Ok (Invoke found, rest))
  | Lex.Keyword Lex.Expect -> (
      let* found, rest = comparison end_at rest in
      let* rest = semicolon end_at rest in
      match found with
      | Compare (relation, actual, expected) -> Ok (Expect { at = token.Lex.at; relation; actual; expected }, rest))
  | Lex.Keyword Lex.If ->
      let* rest = expect (Lex.Punctuation Lex.Open_paren) end_at rest in
      let* condition, rest = condition end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Close_paren) end_at rest in
      let* rest = opening_brace end_at rest in
      let* chosen, rest = steps end_at rest [] in
      let* otherwise, rest = alternative end_at rest in
      Ok (If { at = token.Lex.at; condition; chosen; otherwise }, rest)
  | Lex.Keyword Lex.Return -> (
      match stray_close rest with
      | Some at -> Error (Unmatched_close at)
      | None -> (
          match semicolon end_at rest with
          | Ok after -> Ok (Return_nothing { at = token.Lex.at }, after)
          | Error _ ->
              let* value, rest = expr end_at rest in
              let* rest = semicolon end_at rest in
              Ok (Return { at = token.Lex.at; value }, rest)))
  | Lex.Keyword Lex.Break ->
      let* rest = semicolon end_at rest in
      Ok (Jump { at = token.Lex.at; jump = Break }, rest)
  | Lex.Keyword Lex.Continue ->
      let* rest = semicolon end_at rest in
      Ok (Jump { at = token.Lex.at; jump = Continue }, rest)
  | Lex.Keyword Lex.While ->
      let* rest = expect (Lex.Punctuation Lex.Open_paren) end_at rest in
      let* condition, rest = condition end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Close_paren) end_at rest in
      let* rest = opening_brace end_at rest in
      let* body, rest = nested end_at rest [] in
      Ok (Loop (While { at = token.Lex.at; condition; body }), rest)
  | Lex.Keyword Lex.For ->
      let* rest = expect (Lex.Punctuation Lex.Open_paren) end_at rest in
      let* word, rest = next end_at rest in
      let* () =
        match word.Lex.kind with
        | Lex.Keyword Lex.Const -> Ok ()
        | Lex.Keyword Lex.Let -> Error (Range_let word.Lex.at)
        | Lex.Keyword
            ( Lex.Function | Lex.Return | Lex.Break | Lex.Continue | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else
            | Lex.Expect | Lex.Void | Lex.And | Lex.Or | Lex.Not )
        | Lex.Type _ | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ ->
            Error (Unexpected word)
      in
      let* counter, rest = name end_at rest in
      let* rest = expect (Lex.Keyword Lex.Of) end_at rest in
      let* lo, hi, rest = range end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Close_paren) end_at rest in
      let* rest = opening_brace end_at rest in
      let* body, rest = nested end_at rest [] in
      Ok (Loop (Range { counter; lo; hi; body }), rest)
  | Lex.Keyword (Lex.Let | Lex.Const | Lex.Function | Lex.Of | Lex.Else | Lex.Void | Lex.And | Lex.Or | Lex.Not) | Lex.Type _
  | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ ->
      Error (Unexpected token)

and alternative end_at tokens =
  match tokens with
  | [] -> Ok ([], tokens)
  | token :: rest -> (
      match token.Lex.kind with
      | Lex.Keyword Lex.Else -> (
          let* after, inside = next end_at rest in
          match after.Lex.kind with
          | Lex.Keyword Lex.If ->
              let* found, rest = step end_at rest in
              Ok ([ found ], rest)
          | Lex.Keyword
              ( Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.Break | Lex.Continue | Lex.While | Lex.For | Lex.Of
              | Lex.Else | Lex.Expect | Lex.Void | Lex.And | Lex.Or | Lex.Not )
          | Lex.Type _ | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ -> (
              match role after.Lex.kind with
              | Opening Brace -> steps end_at inside []
              | Opening (Paren | Bracket) | Closing _ | Separator | Annotation | Operator _ | Relation _ | Assignment | Selection
              | Connective _ | Question_mark | Plain ->
                  Error (Unexpected after)))
      | Lex.Keyword
          ( Lex.Let | Lex.Const | Lex.Function | Lex.Return | Lex.Break | Lex.Continue | Lex.While | Lex.For | Lex.Of | Lex.If
          | Lex.Expect | Lex.Void | Lex.And | Lex.Or | Lex.Not )
      | Lex.Type _ | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ ->
          Ok ([], tokens))

and steps end_at tokens acc =
  match tokens with
  | [] -> Error (Ended_early end_at)
  | token :: rest -> (
      match role token.Lex.kind with
      | Closing Brace -> ( match acc with [] -> Error (Unexpected token) | _ :: _ -> Ok (List.rev acc, rest))
      | Closing (Paren | Bracket) | Opening _ | Separator | Annotation | Operator _ | Relation _ | Assignment | Selection
      | Connective _ | Question_mark | Plain ->
          let* found, rest = step end_at tokens in
          steps end_at rest (found :: acc))

and nested end_at tokens acc =
  match tokens with
  | [] -> Error (Ended_early end_at)
  | token :: rest -> (
      match token.Lex.kind with
      | Lex.Keyword Lex.Const ->
          let* found, rest = binding end_at token.Lex.at rest in
          nested end_at rest (Nested_const found :: acc)
      | Lex.Keyword
          ( Lex.Let | Lex.Function | Lex.Return | Lex.Break | Lex.Continue | Lex.While | Lex.For | Lex.Of | Lex.If | Lex.Else
          | Lex.Expect | Lex.Void | Lex.And | Lex.Or | Lex.Not )
      | Lex.Type _ | Lex.Name _ | Lex.Integer _ | Lex.F64_literal _ | Lex.Punctuation _ -> (
          match role token.Lex.kind with
          | Closing Brace -> ( match acc with [] -> Error (Unexpected token) | _ :: _ -> Ok (List.rev acc, rest))
          | Closing (Paren | Bracket) | Opening _ | Separator | Annotation | Operator _ | Relation _ | Assignment | Selection
          | Connective _ | Question_mark | Plain ->
              let* found, rest = step end_at tokens in
              nested end_at rest (Nested_step found :: acc)))

let let_binding end_at at tokens =
  let* bound, rest = name end_at tokens in
  let* typed, rest = typed end_at (Untyped bound) rest in
  match typed with
  | Scalar_typed annotation -> scalar_binding end_at at bound annotation rest
  | Array_typed _ -> Error (Array_let bound)

let rec statement end_at tokens =
  let* token, rest = next end_at tokens in
  match token.Lex.kind with
  | Lex.Keyword Lex.Let ->
      let* found, rest = let_binding end_at token.Lex.at rest in
      Ok (Let found, rest)
  | Lex.Keyword Lex.Const ->
      let* found, rest = binding end_at token.Lex.at rest in
      Ok (Const found, rest)
  | Lex.Keyword Lex.Function ->
      let* named, rest = name end_at rest in
      let* rest = expect (Lex.Punctuation Lex.Open_paren) end_at rest in
      let* parameters, rest = listed end_at (parameter end_at) rest in
      let* gives, rest = given end_at named rest in
      let* rest = expect (Lex.Punctuation Lex.Open_brace) end_at rest in
      let* body, rest = block end_at rest [] in
      Ok (Function { named; parameters; gives; body }, rest)
  | Lex.Name _
  | Lex.Keyword
      ( Lex.Expect | Lex.Void | Lex.And | Lex.Or | Lex.Not | Lex.If | Lex.Return | Lex.Break | Lex.Continue | Lex.While
      | Lex.For ) ->
      let* found, rest = step end_at tokens in
      Ok (Step found, rest)
  | Lex.Keyword (Lex.Of | Lex.Else) | Lex.Type _ | Lex.Integer _ | Lex.F64_literal _
  | Lex.Punctuation _ -> Error (Unexpected token)

and block end_at tokens acc =
  let more () =
    let* found, rest = statement end_at tokens in
    block end_at rest (found :: acc)
  in
  match tokens with
  | [] -> more ()
  | token :: rest -> (
      match role token.Lex.kind with
      | Closing Brace -> Ok (List.rev acc, rest)
      | Closing (Paren | Bracket) | Opening _ | Separator | Annotation | Operator _ | Relation _ | Assignment | Selection
      | Connective _ | Question_mark | Plain ->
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
