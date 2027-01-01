type integer = U8 | U32 | I32 | U64 | I64

let integer_after = function U8 -> Some U32 | U32 -> Some I32 | I32 -> Some U64 | U64 -> Some I64 | I64 -> None

let rec listed after first = first :: (match after first with Some next -> listed after next | None -> [])

let integers = listed integer_after U8

let annotation_of = function
  | U8 -> Parse.U8
  | U32 -> Parse.U32
  | I32 -> Parse.I32
  | U64 -> Parse.U64
  | I64 -> Parse.I64

let integer_text integer = Parse.annotation_text (annotation_of integer)

type signedness = Signed | Unsigned

let signedness = function I32 | I64 -> Signed | U8 | U32 | U64 -> Unsigned
let signednesses = listed (function Signed -> Some Unsigned | Unsigned -> None) Signed

let largest_bits = function
  | U8 -> 255L
  | U32 -> 4294967295L
  | I32 -> Int64.of_int32 Int32.max_int
  | U64 -> -1L
  | I64 -> Int64.max_int

module Unsigned (Largest : sig
  val largest : Int64.t
end) : sig
  type t

  val make : Int64.t -> t
  val bits : t -> Int64.t
end = struct
  type t = Int64.t

  let make bits = if Int64.unsigned_compare bits Largest.largest > 0 then invalid_arg "Vocabulary: out of range" else bits
  let bits value = value
end

module U8 = Unsigned (struct
  let largest = largest_bits U8
end)

module U32 = Unsigned (struct
  let largest = largest_bits U32
end)

module U64 = Unsigned (struct
  let largest = largest_bits U64
end)

type value =
  | U8_value of U8.t
  | U32_value of U32.t
  | I32_value of Int32.t
  | U64_value of U64.t
  | I64_value of Int64.t

let value_of integer bits =
  match integer with
  | U8 -> U8_value (U8.make bits)
  | U32 -> U32_value (U32.make bits)
  | I32 -> I32_value (Int64.to_int32 bits)
  | U64 -> U64_value (U64.make bits)
  | I64 -> I64_value bits

let largest integer = value_of integer (largest_bits integer)

let least integer =
  match integer with
  | U8 | U32 | U64 -> value_of integer 0L
  | I32 -> I32_value Int32.min_int
  | I64 -> I64_value Int64.min_int

let value_bits = function
  | U8_value v -> U8.bits v
  | U32_value v -> U32.bits v
  | I32_value v -> Int64.of_int32 v
  | U64_value v -> U64.bits v
  | I64_value v -> v

let value_text = function
  | U8_value v -> Int64.to_string (U8.bits v)
  | U32_value v -> Int64.to_string (U32.bits v)
  | I32_value v -> Int32.to_string v
  | U64_value v -> Printf.sprintf "%Lu" (U64.bits v)
  | I64_value v -> Int64.to_string v

type integer_valued = Integer_valued
type f64_valued = F64_valued
type _ scalar = Integer_scalar : integer -> integer_valued scalar | F64_scalar : f64_valued scalar
type some_scalar = Some_scalar : 'k scalar -> some_scalar
type (_, _) same = Same : ('a, 'a) same

module Witness : sig
  type 'k t

  val fresh : unit -> 'k t
  val same : 'a t -> 'b t -> ('a, 'b) same option
end = struct
  type _ key = ..

  module type Key = sig
    type k
    type _ key += Key : k key
  end

  type 'k t = (module Key with type k = 'k)

  let fresh (type a) () : a t =
    let module Fresh = struct
      type k = a
      type _ key += Key : k key
    end in
    (module Fresh)

  let same : type a b. a t -> b t -> (a, b) same option = fun (module A) (module B) -> match A.Key with B.Key -> Some Same | _ -> None
end

let same_scalar : type a b. a scalar -> b scalar -> (a, b) same option =
 fun found want ->
  match (found, want) with
  | Integer_scalar f, Integer_scalar w -> if f = w then Some Same else None
  | F64_scalar, F64_scalar -> Some Same
  | Integer_scalar _, F64_scalar | F64_scalar, Integer_scalar _ -> None

let i64_scalar = Integer_scalar I64

let scalar_of = function
  | Parse.U8 -> Some_scalar (Integer_scalar U8)
  | Parse.U32 -> Some_scalar (Integer_scalar U32)
  | Parse.I32 -> Some_scalar (Integer_scalar I32)
  | Parse.U64 -> Some_scalar (Integer_scalar U64)
  | Parse.I64 -> Some_scalar i64_scalar
  | Parse.F64 -> Some_scalar F64_scalar

module F64 : sig
  type t

  val of_parse : Parse.F64.t -> t
  val bits : t -> Int64.t
  val negated : t -> t
end = struct
  type t = Int64.t

  let of_parse f = Parse.F64.bits f
  let bits f = f
  let negated f = Int64.logxor f Int64.min_int
end

let limbs_of_any_f64 = 200

let f64_digits mantissa power =
  let limbs = Array.make limbs_of_any_f64 0 in
  let rec split m used =
    if Int64.equal m 0L then used
    else (
      limbs.(used) <- Int64.to_int (Int64.rem m 10000L);
      split (Int64.div m 10000L) (used + 1))
  in
  let factor = if power >= 0 then 2 else 5 in
  let rec times used carry k =
    if k = used then
      if carry = 0 then used
      else (
        limbs.(used) <- carry;
        used + 1)
    else
      let v = (limbs.(k) * factor) + carry in
      limbs.(k) <- v mod 10000;
      times used (v / 10000) (k + 1)
  in
  let rec scale used count = if count = 0 then used else scale (times used 0 0) (count - 1) in
  let used = scale (split mantissa 0) (abs power) in
  let four limb =
    let text = string_of_int limb in
    String.make (4 - String.length text) '0' ^ text
  in
  String.concat "" (List.init used (fun k -> if k = 0 then string_of_int limbs.(used - 1) else four limbs.(used - 1 - k)))

let f64_text bits =
  let biased = Int64.to_int (Int64.logand (Int64.shift_right_logical bits 52) 0x7FFL) in
  let fraction = Int64.logand bits 0xFFFFFFFFFFFFFL in
  let sign = if Int64.compare bits 0L < 0 then "-" else "" in
  if biased = 0x7FF then if Int64.equal fraction 0L then sign ^ "inf" else "nan"
  else if biased = 0 && Int64.equal fraction 0L then sign ^ "0.0000000000000000e+00"
  else
    let mantissa, power = if biased = 0 then (fraction, -1074) else (Int64.logor fraction 0x10000000000000L, biased - 1075) in
    let digits = f64_digits mantissa power in
    let count = String.length digits in
    let digit k = if k < count then Char.code digits.[k] - Char.code '0' else 0 in
    let rec sticky k = k < count && (digit k <> 0 || sticky (k + 1)) in
    let up = count > 17 && (digit 17 > 5 || (digit 17 = 5 && (sticky 18 || digit 16 mod 2 = 1))) in
    let kept = Array.init 17 digit in
    let rec carry k =
      if k < 0 then true
      else if kept.(k) = 9 then (
        kept.(k) <- 0;
        carry (k - 1))
      else (
        kept.(k) <- kept.(k) + 1;
        false)
    in
    let overflowed = up && carry 16 in
    if overflowed then kept.(0) <- 1;
    let exponent = count - 1 - (if power < 0 then -power else 0) + if overflowed then 1 else 0 in
    let shown k = String.make 1 (Char.chr (Char.code '0' + kept.(k))) in
    let magnitude = abs exponent in
    sign ^ shown 0 ^ "." ^ String.concat "" (List.init 16 (fun k -> shown (k + 1)))
    ^ (if exponent < 0 then "e-" else "e+")
    ^ (if magnitude < 10 then "0" else "")
    ^ string_of_int magnitude

type _ operator =
  | Add : 'k operator
  | Subtract : 'k operator
  | Multiply : 'k operator
  | Divide : 'k operator
  | Remainder : integer_valued operator

type relation = Less | Less_equal | Greater | Greater_equal | Equal | Not_equal
type rounding = Ties_to_even | Toward_zero

let roundings = listed (function Ties_to_even -> Some Toward_zero | Toward_zero -> None) Ties_to_even

type position = { line : int; column : int }

type nothing = |

let never (n : nothing) = match n with _ -> .

type jump = Break | Continue

type ending = Newline | Same_line

let endings = listed (function Newline -> Some Same_line | Same_line -> None) Newline

type piece = Text of string | Got | Expected

type trap = Overflow of integer | Division_by_zero | Call_too_deep | Index_out_of_bounds | Out_of_memory | No_i64 | Machine_out_of_memory

let trap_after = function
  | Overflow integer -> Some (match integer_after integer with Some next -> Overflow next | None -> Division_by_zero)
  | Division_by_zero -> Some Call_too_deep
  | Call_too_deep -> Some Index_out_of_bounds
  | Index_out_of_bounds -> Some Out_of_memory
  | Out_of_memory -> Some No_i64
  | No_i64 -> Some Machine_out_of_memory
  | Machine_out_of_memory -> None

let traps = listed trap_after (Overflow U8)

let trap_text = function
  | Overflow integer -> "kava: " ^ integer_text integer ^ " overflow\n"
  | Division_by_zero -> "kava: division by zero\n"
  | Call_too_deep -> "kava: call stack too deep\n"
  | Index_out_of_bounds -> "kava: index out of bounds\n"
  | Out_of_memory -> "kava: out of memory\n"
  | No_i64 -> "kava: no i64 for nan, an infinity or a value past i64\n"
  | Machine_out_of_memory -> "kava: the machine ran out of memory before kava's heap budget\n"

let failure_status = 1
let trap_status = function
  | Overflow (U8 | U32 | I32 | U64 | I64) | Division_by_zero | Call_too_deep | Index_out_of_bounds | Out_of_memory | No_i64 | Machine_out_of_memory -> failure_status
let position_text { line; column } = Parse.line_column_text ~line ~column

let relations =
  listed
    (function
      | Less -> Some Less_equal
      | Less_equal -> Some Greater
      | Greater -> Some Greater_equal
      | Greater_equal -> Some Equal
      | Equal -> Some Not_equal
      | Not_equal -> None)
    Less

let relation_text = function
  | Less -> "<"
  | Less_equal -> "<="
  | Greater -> ">"
  | Greater_equal -> ">="
  | Equal -> "=="
  | Not_equal -> "!="

let expect_message at relation =
  [ Text ("kava: expect failed " ^ position_text at ^ ": got "); Got;
    Text (", expected " ^ relation_text relation ^ " "); Expected; Text "\n" ]

let relation_of = function
  | Parse.Less -> Less
  | Parse.Less_equal -> Less_equal
  | Parse.Greater -> Greater
  | Parse.Greater_equal -> Greater_equal
  | Parse.Equal -> Equal
  | Parse.Not_equal -> Not_equal

let jump_of = function Parse.Break -> Break | Parse.Continue -> Continue

let position_of at = { line = Parse.line_of at; column = Parse.column_of at }

let depth_limit = 1000
let heap_budget_bytes = 64 * 1024 * 1024

let element_bytes (Some_scalar scalar) =
  match scalar with
  | Integer_scalar U8 -> 1
  | Integer_scalar (U32 | I32) -> 4
  | Integer_scalar (U64 | I64) | F64_scalar -> 8

let value_integer = function
  | U8_value _ -> U8
  | U32_value _ -> U32
  | I32_value _ -> I32
  | U64_value _ -> U64
  | I64_value _ -> I64

let line_start = "line "
let line_between = " "
