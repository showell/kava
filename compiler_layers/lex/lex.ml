type position = { line : int; column : int }

type punctuation =
  | Equals
  | Plus
  | Minus
  | Star
  | Slash
  | Percent
  | Less
  | Less_equal
  | Greater
  | Greater_equal
  | Double_equal
  | Not_equal
  | Question
  | Colon
  | Semicolon
  | Comma
  | Open_paren
  | Close_paren
  | Open_brace
  | Close_brace
  | Open_bracket
  | Close_bracket
  | Dot

module Magnitude : sig
  type t

  val of_digits : string -> t option
  val largest : t
  val bits : t -> Int64.t
  val to_string : t -> string
end = struct
  type t = Int64.t

  let largest = -1L

  let of_digits digits =
    let ten = 10L in
    let rec go i acc =
      if i = String.length digits then Some acc
      else
        let digit = Int64.of_int (Char.code digits.[i] - Char.code '0') in
        if Int64.unsigned_compare acc (Int64.unsigned_div (Int64.sub largest digit) ten) > 0 then None
        else go (i + 1) (Int64.add (Int64.mul acc ten) digit)
    in
    go 0 0L

  let bits magnitude = magnitude
  let to_string magnitude = Printf.sprintf "%Lu" magnitude
end

module F64 : sig
  type t

  val of_spelling : string -> t option
  val spelling : t -> string
  val bits : t -> Int64.t
end = struct
  type t = { spelling : string; bits : Int64.t }

  let of_spelling spelling =
    let value = float_of_string spelling in
    if Float.is_finite value then Some { spelling; bits = Int64.bits_of_float value } else None

  let spelling { spelling; bits = _ } = spelling
  let bits { spelling = _; bits } = bits
end

type type_word = U8_word | U32_word | I32_word | U64_word | I64_word | F64_word
type keyword = Let | Const | Function | Return | Break | Continue | While | For | Of | If | Else | Expect | Void | And | Or | Not
type kind = Keyword of keyword | Type of type_word | Name of string | Integer of Magnitude.t | F64_literal of F64.t | Punctuation of punctuation
type token = { kind : kind; at : position }
type tokens = { tokens : token list; end_at : position }

type refusal =
  | Unexpected_character of char * position
  | Integer_too_large of position
  | Leading_zero of position
  | F64_too_large of position

let punctuation_text = function
  | Equals -> "="
  | Plus -> "+"
  | Minus -> "-"
  | Star -> "*"
  | Slash -> "/"
  | Percent -> "%"
  | Less -> "<"
  | Less_equal -> "<="
  | Greater -> ">"
  | Greater_equal -> ">="
  | Double_equal -> "=="
  | Not_equal -> "!="
  | Question -> "?"
  | Colon -> ":"
  | Semicolon -> ";"
  | Comma -> ","
  | Open_paren -> "("
  | Close_paren -> ")"
  | Open_brace -> "{"
  | Close_brace -> "}"
  | Open_bracket -> "["
  | Close_bracket -> "]"
  | Dot -> "."

let type_word_text = function
  | U8_word -> "u8"
  | U32_word -> "u32"
  | I32_word -> "i32"
  | U64_word -> "u64"
  | I64_word -> "i64"
  | F64_word -> "f64"

let keyword_text = function
  | Let -> "let"
  | Const -> "const"
  | Function -> "function"
  | Return -> "return"
  | Break -> "break"
  | Continue -> "continue"
  | While -> "while"
  | For -> "for"
  | Of -> "of"
  | If -> "if"
  | Else -> "else"
  | Expect -> "expect"
  | Void -> "void"
  | And -> "and"
  | Or -> "or"
  | Not -> "not"

let text = function
  | Keyword k -> keyword_text k
  | Type word -> type_word_text word
  | Name spelling -> spelling
  | Integer n -> Magnitude.to_string n
  | F64_literal f -> F64.spelling f
  | Punctuation p -> punctuation_text p

let line_column_text ~line ~column = Printf.sprintf "(line %d, column %d)" line column
let refused what = "kava: refused: " ^ what ^ "\n"
let refused_at what { line; column } = refused (what ^ " " ^ line_column_text ~line ~column)

let refusal_text = function
  | Unexpected_character (c, at) -> refused_at (Printf.sprintf "the character `%s` is not in kava" (Char.escaped c)) at
  | Integer_too_large at -> refused_at ("this integer is past the largest kava reads, " ^ Magnitude.to_string Magnitude.largest) at
  | Leading_zero at -> refused_at "a number starts with 0 only when its whole part is 0" at
  | F64_too_large at -> refused_at "this f64 literal is past the largest f64" at
let is_digit c = c >= '0' && c <= '9'
let is_word_start c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
let is_word c = is_word_start c || is_digit c

let rec scan keep source i =
  if i < String.length source && keep source.[i] then scan keep source (i + 1) else i

let rec line_end source i =
  if i < String.length source && source.[i] <> '\n' then line_end source (i + 1) else i

let word = function
  | "let" -> Keyword Let
  | "const" -> Keyword Const
  | "function" -> Keyword Function
  | "return" -> Keyword Return
  | "break" -> Keyword Break
  | "continue" -> Keyword Continue
  | "while" -> Keyword While
  | "for" -> Keyword For
  | "of" -> Keyword Of
  | "if" -> Keyword If
  | "else" -> Keyword Else
  | "and" -> Keyword And
  | "or" -> Keyword Or
  | "not" -> Keyword Not
  | "expect" -> Keyword Expect
  | "void" -> Keyword Void
  | "u8" -> Type U8_word
  | "u32" -> Type U32_word
  | "u64" -> Type U64_word
  | "i32" -> Type I32_word
  | "i64" -> Type I64_word
  | "f64" -> Type F64_word
  | spelling -> Name spelling

let run source =
  let length = String.length source in
  let rec go i line column acc =
    let at = { line; column } in
    if i >= length then Ok { tokens = List.rev acc; end_at = at }
    else
      let take stop kind = go stop line (column + stop - i) ({ kind; at } :: acc) in
      let single p = take (i + 1) (Punctuation p) in
      match source.[i] with
      | ' ' -> go (i + 1) line (column + 1) acc
      | '\n' -> go (i + 1) (line + 1) 1 acc
      | '/' when i + 1 < length && source.[i + 1] = '/' ->
          let stop = line_end source i in
          go stop line (column + stop - i) acc
      | '=' when i + 1 < length && source.[i + 1] = '=' -> take (i + 2) (Punctuation Double_equal)
      | '<' when i + 1 < length && source.[i + 1] = '=' -> take (i + 2) (Punctuation Less_equal)
      | '>' when i + 1 < length && source.[i + 1] = '=' -> take (i + 2) (Punctuation Greater_equal)
      | '!' when i + 1 < length && source.[i + 1] = '=' -> take (i + 2) (Punctuation Not_equal)
      | '=' -> single Equals
      | '>' -> single Greater
      | '+' -> single Plus
      | '-' -> single Minus
      | '*' -> single Star
      | '/' -> single Slash
      | '%' -> single Percent
      | '<' -> single Less
      | '?' -> single Question
      | ':' -> single Colon
      | ';' -> single Semicolon
      | ',' -> single Comma
      | '(' -> single Open_paren
      | ')' -> single Close_paren
      | '{' -> single Open_brace
      | '}' -> single Close_brace
      | '[' -> single Open_bracket
      | ']' -> single Close_bracket
      | '.' -> single Dot
      | c when is_digit c -> (
          let stop = scan is_digit source i in
          if c = '0' && stop > i + 1 then Error (Leading_zero at)
          else if stop + 1 < length && source.[stop] = '.' && is_digit source.[stop + 1] then
            let fraction = scan is_digit source (stop + 1) in
            match F64.of_spelling (String.sub source i (fraction - i)) with
            | None -> Error (F64_too_large at)
            | Some f -> take fraction (F64_literal f)
          else
            match Magnitude.of_digits (String.sub source i (stop - i)) with
            | None -> Error (Integer_too_large at)
            | Some n -> take stop (Integer n))
      | c when is_word_start c ->
          let stop = scan is_word source i in
          take stop (word (String.sub source i (stop - i)))
      | c -> Error (Unexpected_character (c, at))
  in
  go 0 1 1 []
