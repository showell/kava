type position = { line : int; column : int }

type punctuation =
  | Equals
  | Plus
  | Minus
  | Star
  | Slash
  | Percent
  | Less
  | Question
  | Colon
  | Semicolon
  | Open_paren
  | Close_paren
  | Open_brace
  | Close_brace

type type_word = I32_word | I64_word
type kind = Let | Function | Return | While | Type of type_word | Name of string | Integer of Int64.t | Punctuation of punctuation
type token = { kind : kind; at : position }
type tokens = { tokens : token list; end_at : position }
type unbuilt = Const

type refusal =
  | Unbuilt_word of unbuilt * position
  | Unexpected_character of char * position
  | Integer_too_large of position
  | Leading_zero of position

let punctuation_text = function
  | Equals -> "="
  | Plus -> "+"
  | Minus -> "-"
  | Star -> "*"
  | Slash -> "/"
  | Percent -> "%"
  | Less -> "<"
  | Question -> "?"
  | Colon -> ":"
  | Semicolon -> ";"
  | Open_paren -> "("
  | Close_paren -> ")"
  | Open_brace -> "{"
  | Close_brace -> "}"

let type_word_text = function I32_word -> "i32" | I64_word -> "i64"

let text = function
  | Let -> "let"
  | Function -> "function"
  | Return -> "return"
  | While -> "while"
  | Type word -> type_word_text word
  | Name spelling -> spelling
  | Integer n -> Int64.to_string n
  | Punctuation p -> punctuation_text p

let unbuilt_text = function Const -> "const"
let is_digit c = c >= '0' && c <= '9'
let is_word_start c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_'
let is_word c = is_word_start c || is_digit c

let rec scan keep source i =
  if i < String.length source && keep source.[i] then scan keep source (i + 1) else i

let rec line_end source i =
  if i < String.length source && source.[i] <> '\n' then line_end source (i + 1) else i

let integer_of_digits source start stop =
  let rec go i acc =
    if i = stop then Some acc
    else
      let digit = Int64.of_int (Char.code source.[i] - Char.code '0') in
      if Int64.compare acc (Int64.div (Int64.sub Int64.max_int digit) 10L) > 0 then None
      else go (i + 1) (Int64.add (Int64.mul acc 10L) digit)
  in
  go start 0L

let word spelling at =
  match spelling with
  | "let" -> Ok Let
  | "function" -> Ok Function
  | "return" -> Ok Return
  | "while" -> Ok While
  | "i32" -> Ok (Type I32_word)
  | "i64" -> Ok (Type I64_word)
  | "const" -> Error (Unbuilt_word (Const, at))
  | _ -> Ok (Name spelling)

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
      | '=' -> single Equals
      | '+' -> single Plus
      | '-' -> single Minus
      | '*' -> single Star
      | '/' -> single Slash
      | '%' -> single Percent
      | '<' -> single Less
      | '?' -> single Question
      | ':' -> single Colon
      | ';' -> single Semicolon
      | '(' -> single Open_paren
      | ')' -> single Close_paren
      | '{' -> single Open_brace
      | '}' -> single Close_brace
      | c when is_digit c -> (
          let stop = scan is_digit source i in
          if c = '0' && stop > i + 1 then Error (Leading_zero at)
          else
            match integer_of_digits source i stop with
            | None -> Error (Integer_too_large at)
            | Some n -> take stop (Integer n))
      | c when is_word_start c -> (
          let stop = scan is_word source i in
          match word (String.sub source i (stop - i)) at with
          | Error refusal -> Error refusal
          | Ok kind -> take stop kind)
      | c -> Error (Unexpected_character (c, at))
  in
  go 0 1 1 []
