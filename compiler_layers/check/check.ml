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

  let make bits = if Int64.unsigned_compare bits Largest.largest > 0 then invalid_arg "Check: out of range" else bits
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

module Frame_slot : sig
  type t

  val make : int -> t
  val index : t -> int
end = struct
  type t = int

  let make index = index
  let index slot = slot
end

module Local : sig
  type 'k t

  val make : int -> 'k scalar -> 'k t
  val frame_slot : 'k t -> Frame_slot.t
  val scalar : 'k t -> 'k scalar
end = struct
  type 'k t = { frame_slot : Frame_slot.t; scalar : 'k scalar }

  let make index scalar = { frame_slot = Frame_slot.make index; scalar }
  let frame_slot { frame_slot; scalar = _ } = frame_slot
  let scalar { frame_slot = _; scalar } = scalar
end

module Array_local : sig
  type 'k t

  val make : int -> 'k scalar -> 'k t
  val frame_slot : 'k t -> Frame_slot.t
  val scalar : 'k t -> 'k scalar
end = struct
  type 'k t = { frame_slot : Frame_slot.t; scalar : 'k scalar }

  let make index scalar = { frame_slot = Frame_slot.make index; scalar }
  let frame_slot { frame_slot; scalar = _ } = frame_slot
  let scalar { frame_slot = _; scalar } = scalar
end

type parameter = Scalar_parameter : 'k Local.t -> parameter | Array_parameter : 'k Array_local.t -> parameter

let parameter_of index = function
  | Parse.Scalar_typed annotation -> (
      match scalar_of annotation with Some_scalar scalar -> Scalar_parameter (Local.make index scalar))
  | Parse.Array_typed annotation -> (
      match scalar_of annotation with Some_scalar scalar -> Array_parameter (Array_local.make index scalar))

module Func : sig
  type 'gives t

  val make : int -> Parse.typed list -> 'gives -> 'gives t
  val index : 'gives t -> int
  val parameters : 'gives t -> parameter list
  val gives : 'gives t -> 'gives
  val numbered : int -> 'gives t -> 'gives t
end = struct
  type 'gives t = { index : int; parameters : parameter list; gives : 'gives }

  let make index takes gives = { index; parameters = List.mapi parameter_of takes; gives }
  let numbered index { index = _; parameters; gives } = { index; parameters; gives }
  let index { index; parameters = _; gives = _ } = index
  let parameters { index = _; parameters; gives = _ } = parameters
  let gives { index = _; parameters = _; gives } = gives
end

module Global : sig
  type 'k t

  val make : int -> 'k scalar -> 'k t
  val index : 'k t -> int
  val scalar : 'k t -> 'k scalar
end = struct
  type 'k t = { index : int; scalar : 'k scalar }

  let make index scalar = { index; scalar }
  let index { index; scalar = _ } = index
  let scalar { index = _; scalar } = scalar
end

module Array_global : sig
  type 'k t

  val make : int -> 'k scalar -> 'k t
  val index : 'k t -> int
  val scalar : 'k t -> 'k scalar
end = struct
  type 'k t = { index : int; scalar : 'k scalar }

  let make index scalar = { index; scalar }
  let index { index; scalar = _ } = index
  let scalar { index = _; scalar } = scalar
end

type 'k held = Local_held of 'k Array_local.t | Global_held of 'k Array_global.t
type some_held = Some_held : 'k held -> some_held

let held_scalar = function
  | Local_held local -> Array_local.scalar local
  | Global_held global -> Array_global.scalar global

let array_local_slot local = Frame_slot.index (Array_local.frame_slot local)
let local_slot local = Frame_slot.index (Local.frame_slot local)

let same_held : type a b. a held -> b held -> (a, b) same option =
 fun found want ->
  match same_scalar (held_scalar found) (held_scalar want) with
  | None -> None
  | Some Same -> (
      match (found, want) with
      | Local_held f, Local_held w -> if array_local_slot f = array_local_slot w then Some Same else None
      | Global_held f, Global_held w -> if Array_global.index f = Array_global.index w then Some Same else None
      | Local_held _, Global_held _ | Global_held _, Local_held _ -> None)

let same_array found want =
  match (found, want) with Some_held f, Some_held w -> Option.is_some (same_held f w)

module Proof : sig
  type 'k t

  val make : integer_valued Local.t -> 'k held -> 'k t
  val counter : 'k t -> integer_valued Local.t
  val held : 'k t -> 'k held
end = struct
  type 'k t = { counter : integer_valued Local.t; held : 'k held }

  let make counter held = { counter; held }
  let counter { counter; held = _ } = counter
  let held { counter = _; held } = held
end

module Guard : sig
  type t

  val make : 'k Proof.t -> some_held -> t
  val counter : t -> integer_valued Local.t
  val held : t -> some_held
end = struct
  type t = { counter : integer_valued Local.t; held : some_held }

  let make proof held = { counter = Proof.counter proof; held }
  let counter { counter; held = _ } = counter
  let held { counter = _; held } = held
end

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

type _ operand =
  | Constant : value -> integer_valued operand
  | F64_constant : F64.t -> f64_valued operand
  | Read : 'k Local.t -> 'k operand
  | Read_global : 'k Global.t -> 'k operand
  | Call : { func : 'k scalar Func.t; arguments : argument list } -> 'k operand
  | Index : { held : 'k held; index : integer_valued arithmetic } -> 'k operand
  | Index_proved : 'k Proof.t -> 'k operand
  | Length : 'h held -> integer_valued operand
  | Sqrt : f64_valued expr -> f64_valued operand
  | To_f64 : integer_valued expr -> f64_valued operand
  | Widened : { argument : integer_valued expr; wider : integer } -> integer_valued operand
  | Rounded_to_i64 : { argument : f64_valued expr; rounding : rounding } -> integer_valued operand
  | Negate : 'k arithmetic -> 'k operand
  | Chosen : { condition : comparison; chosen : 'k expr; otherwise : 'k expr } -> 'k operand
and argument =
  | Scalar_argument : { parameter : 'k Local.t; value : 'k expr } -> argument
  | Array_argument : { parameter : 'k Array_local.t; array : 'k array_expr } -> argument
and _ array_expr =
  | Held : 'k held -> 'k array_expr
  | Choose_held : { condition : comparison; chosen : 'k array_expr; otherwise : 'k array_expr } -> 'k array_expr
and _ arithmetic =
  | Operand : 'k operand -> 'k arithmetic
  | Binary : 'k operator * 'k arithmetic * 'k arithmetic -> 'k arithmetic
and _ expr =
  | Arithmetic : 'k arithmetic -> 'k expr
  | Choose : { condition : comparison; chosen : 'k expr; otherwise : 'k expr } -> 'k expr
and comparison = Compare : relation * 'k arithmetic * 'k arithmetic -> comparison

type nothing = |

let never (n : nothing) = match n with _ -> .

type store = Store : { local : 'k Local.t; init : 'k expr } -> store
type body_lengths = Some_length_may_change | Every_length_fixed of some_held list
type lengths = Lengths_of_its_body of body_lengths | Lengths_fixed_outside
type guard = Unguarded | Guarded_by of Guard.t

type ending = Newline | Same_line

let endings = listed (function Newline -> Some Same_line | Same_line -> None) Newline

type 'returns step =
  | Print : { ending : ending; value : 'k expr } -> 'returns step
  | Draw_line : { x1 : f64_valued expr; y1 : f64_valued expr; x2 : f64_valued expr; y2 : f64_valued expr } -> 'returns step
  | Assign : { local : 'k Local.t; value : 'k expr } -> 'returns step
  | Assign_index : { held : 'k held; index : integer_valued arithmetic; value : 'k expr } -> 'returns step
  | Assign_proved : { proof : 'k Proof.t; value : 'k expr } -> 'returns step
  | Push : { held : 'k held; value : 'k expr } -> 'returns step
  | Expect : { at : position; relation : relation; actual : 'k arithmetic; expected : 'k arithmetic } -> 'returns step
  | If : { condition : comparison; chosen : 'returns statement list; otherwise : 'returns statement list } -> 'returns step
  | Run : { func : unit Func.t; arguments : argument list } -> 'returns step
  | Return : 'returns -> 'returns step
  | Loop : 'returns loop -> 'returns step
and 'returns looped = Bind_each of store | Each of 'returns step
and 'returns loop =
  | While of { condition : comparison; body : 'returns looped list }
  | Range of {
      counter : integer_valued Local.t;
      limit : integer_valued Local.t;
      lo : integer_valued arithmetic;
      hi : integer_valued arithmetic;
      body : 'returns looped list;
      lengths : lengths;
      guard : guard;
    }
and 'returns statement = Bind of store | Step of 'returns step

type piece = Text of string | Got | Expected

type 'returns range_loop = { set_counter : store; set_limit : store; condition : comparison; body : 'returns looped list }

type 'k valued_body =
  | Valued_returns_anywhere of 'k expr statement list
  | Valued_returns_at_end of { statements : nothing statement list; gives : 'k expr }

type void_body = Void_returns_anywhere of unit statement list | Void_returns_at_end of nothing statement list

type func =
  | Valued : { id : 'k scalar Func.t; body : 'k valued_body } -> func
  | Void : { id : unit Func.t; body : void_body } -> func
type top =
  | Set_global : { global : 'k Global.t; init : 'k expr } -> top
  | Set_array_global : { global : 'k Array_global.t; elements : 'k expr list } -> top
  | Statement : nothing statement -> top
type checked = { functions : func list; main : top list }
type trap = Overflow of integer | Division_by_zero | Call_too_deep | Index_out_of_bounds | Out_of_memory | No_i64

let trap_after = function
  | Overflow integer -> Some (match integer_after integer with Some next -> Overflow next | None -> Division_by_zero)
  | Division_by_zero -> Some Call_too_deep
  | Call_too_deep -> Some Index_out_of_bounds
  | Index_out_of_bounds -> Some Out_of_memory
  | Out_of_memory -> Some No_i64
  | No_i64 -> None

let traps = listed trap_after (Overflow U8)

let trap_text = function
  | Overflow integer -> "kava: " ^ integer_text integer ^ " overflow\n"
  | Division_by_zero -> "kava: division by zero\n"
  | Call_too_deep -> "kava: call stack too deep\n"
  | Index_out_of_bounds -> "kava: index out of bounds\n"
  | Out_of_memory -> "kava: out of memory\n"
  | No_i64 -> "kava: no i64 for nan, an infinity or a value past i64\n"

let failure_status = 1
let trap_status = function
  | Overflow (U8 | U32 | I32 | U64 | I64) | Division_by_zero | Call_too_deep | Index_out_of_bounds | Out_of_memory | No_i64 -> failure_status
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

let position_of at = { line = Parse.line_of at; column = Parse.column_of at }

let depth_limit = 1000

let value_integer = function
  | U8_value _ -> U8
  | U32_value _ -> U32
  | I32_value _ -> I32
  | U64_value _ -> U64
  | I64_value _ -> I64

let rec operand_scalar : type k. k operand -> k scalar = function
  | Constant value -> Integer_scalar (value_integer value)
  | F64_constant _ -> F64_scalar
  | Sqrt _ -> F64_scalar
  | To_f64 _ -> F64_scalar
  | Widened { argument = _; wider } -> Integer_scalar wider
  | Rounded_to_i64 _ -> i64_scalar
  | Negate a -> arithmetic_scalar a
  | Read local -> Local.scalar local
  | Read_global global -> Global.scalar global
  | Call { func; arguments = _ } -> Func.gives func
  | Index { held; index = _ } -> held_scalar held
  | Index_proved proof -> held_scalar (Proof.held proof)
  | Length _ -> i64_scalar
  | Chosen { condition = _; chosen; otherwise = _ } -> expr_scalar chosen

and arithmetic_scalar : type k. k arithmetic -> k scalar = function
  | Operand o -> operand_scalar o
  | Binary (_, left, _) -> arithmetic_scalar left

and expr_scalar : type k. k expr -> k scalar = function
  | Arithmetic s -> arithmetic_scalar s
  | Choose { condition = _; chosen; otherwise = _ } -> expr_scalar chosen

let as_literal : type k. k expr -> k operand option = function
  | Choose _ | Arithmetic (Binary _) -> None
  | Arithmetic (Operand o) -> (
      match o with
      | Constant _ | F64_constant _ -> Some o
      | Read _ | Read_global _ | Call _ | Index _ | Index_proved _ | Length _ | Sqrt _ | To_f64 _ | Widened _ | Rounded_to_i64 _ | Negate _ | Chosen _ -> None)

let literal_bits : type k. k operand -> Int64.t option = function
  | Constant value -> Some (value_bits value)
  | F64_constant f -> Some (F64.bits f)
  | Read _ | Read_global _ | Call _ | Index _ | Index_proved _ | Length _ | Sqrt _ | To_f64 _ | Widened _ | Rounded_to_i64 _ | Negate _ | Chosen _ -> None

let as_constant e = Option.bind (as_literal e) literal_bits

type refusal =
  | Unknown_name of Parse.name
  | Bound_twice of Parse.name
  | Unknown_function of Parse.name
  | Not_a_value of Parse.name
  | No_value of Parse.name
  | Value_dropped of Parse.name
  | Nothing_runs
  | Not_assignable of Parse.name
  | Never_assigned of Parse.name
  | Type_mismatch of { at : Parse.name; wanted : some_scalar; found : some_scalar }
  | Literal_too_large of { at : Parse.position; integer : integer }
  | Literal_too_small of { at : Parse.position; integer : integer }
  | Unsigned_negation of { at : Parse.position; integer : integer }
  | Untyped_literal of Parse.position
  | Zero_divisor of Parse.position
  | Argument_count of { at : Parse.name; wanted : int; found : int }
  | Nested_function of Parse.name
  | Missing_return of Parse.name
  | Unreachable of Parse.position
  | Return_outside_function of Parse.position
  | Return_without_value of Parse.position
  | Return_value_in_void of Parse.position
  | Array_where_scalar of { at : Parse.position; wanted : some_scalar }
  | Array_printed of { at : Parse.position; printer : Parse.name }
  | Scalar_where_array of { at : Parse.position; found : some_scalar }
  | F64_where_integer of { at : Parse.position; wanted : integer }
  | Integer_literal_where_f64 of Parse.position
  | No_conversion of { at : Parse.name; found : some_scalar }
  | F64_remainder of Parse.position
  | F64_bare_literal of Parse.position
  | Range_f64_bounds of Parse.position
  | Array_binding of Parse.name
  | Array_gives of { at : Parse.name; wanted : some_scalar; found : some_scalar }
  | Length_gives of { at : Parse.name; wanted : some_scalar }
  | Array_mismatch of { at : Parse.name; wanted : some_scalar; found : some_scalar }
  | Array_assigned of Parse.name

let scalar_text = function Some_scalar (Integer_scalar integer) -> integer_text integer | Some_scalar F64_scalar -> "f64"
let scalar_article_text = function Some_scalar (Integer_scalar _) -> "an integer" | Some_scalar F64_scalar -> "an f64"

let refusal_text = function
  | Unknown_name name -> Parse.refused_at (Printf.sprintf "`%s` is not bound" name.Parse.spelling) name.Parse.at
  | Bound_twice name -> Parse.refused_at (Printf.sprintf "`%s` is already bound; a name is bound once" name.Parse.spelling) name.Parse.at
  | Unknown_function name -> Parse.refused_at (Printf.sprintf "`%s` is not a function" name.Parse.spelling) name.Parse.at
  | Not_a_value name -> Parse.refused_at (Printf.sprintf "`%s` is a function, not a value" name.Parse.spelling) name.Parse.at
  | No_value name -> Parse.refused_at (Printf.sprintf "`%s` gives no value" name.Parse.spelling) name.Parse.at
  | Value_dropped name -> Parse.refused_at (Printf.sprintf "`%s` gives a value this statement would drop" name.Parse.spelling) name.Parse.at
  | Nothing_runs -> Parse.refused "nothing runs; the program only defines functions"
  | Not_assignable name -> Parse.refused_at (Printf.sprintf "`%s` is not a let; only a let can be assigned" name.Parse.spelling) name.Parse.at
  | Never_assigned name ->
      Parse.refused_at (Printf.sprintf "`%s` is a let that nothing assigns again; declare it const" name.Parse.spelling) name.Parse.at
  | Type_mismatch { at = name; wanted; found } ->
      Parse.refused_at
        (Printf.sprintf "`%s` has type %s where %s is wanted" name.Parse.spelling (scalar_text found) (scalar_text wanted))
        name.Parse.at
  | Literal_too_large { at; integer } ->
      Parse.refused_at
        (Printf.sprintf "this literal is past the largest %s, %s" (integer_text integer) (value_text (largest integer)))
        at
  | Literal_too_small { at; integer } ->
      Parse.refused_at
        (Printf.sprintf "this literal is past the least %s, %s" (integer_text integer) (value_text (least integer)))
        at
  | Unsigned_negation { at; integer } ->
      Parse.refused_at (Printf.sprintf "this negates a %s; kava negates only i32, i64 and f64" (integer_text integer)) at
  | Untyped_literal at -> Parse.refused_at "this literal has no declared type; give it one with an annotated const or let" at
  | Zero_divisor at -> Parse.refused_at "this divides by a literal 0, which always traps" at
  | Nested_function name ->
      Parse.refused_at (Printf.sprintf "`%s` is defined inside a function; kava functions are defined at the top level" name.Parse.spelling) name.Parse.at
  | Missing_return name -> Parse.refused_at (Printf.sprintf "`%s` can reach its end without a return" name.Parse.spelling) name.Parse.at
  | Unreachable at -> Parse.refused_at "this code can't be reached; it follows a return" at
  | Return_outside_function at -> Parse.refused_at "this return is outside a function" at
  | Return_without_value at -> Parse.refused_at "this return gives no value, but its function gives one" at
  | Return_value_in_void at -> Parse.refused_at "this return gives a value, but its function is void" at
  | Array_where_scalar { at; wanted } -> Parse.refused_at ("an array is here where " ^ scalar_article_text wanted ^ " is wanted") at
  | Array_printed { at; printer } ->
      Parse.refused_at (Printf.sprintf "`%s` prints one integer or f64, not an array" printer.Parse.spelling) at
  | Scalar_where_array { at; found } -> Parse.refused_at (scalar_article_text found ^ " is here where an array is wanted") at
  | F64_where_integer { at; wanted } -> Parse.refused_at ("an f64 is here where " ^ integer_text wanted ^ " is wanted") at
  | Integer_literal_where_f64 at -> Parse.refused_at "an integer literal is here where an f64 is wanted; an f64 literal has a point, as in 1.0" at
  | No_conversion { at = name; found } ->
      Parse.refused_at (Printf.sprintf "`%s` takes no %s: kava has no such conversion" name.Parse.spelling (scalar_text found)) name.Parse.at
  | F64_remainder at -> Parse.refused_at "% is an integer operator; kava has no % for f64" at
  | F64_bare_literal at -> Parse.refused_at "inside an operation only 0.0, 1.0 and 2.0 stand bare; name this number with a const" at
  | Range_f64_bounds at -> Parse.refused_at "a range counts with an integer" at
  | Array_gives { at = name; wanted; found } ->
      Parse.refused_at
        (Printf.sprintf "`%s` holds %s where %s is wanted" name.Parse.spelling (scalar_text found) (scalar_text wanted))
        name.Parse.at
  | Length_gives { at = name; wanted } ->
      Parse.refused_at
        (Printf.sprintf "`%s.length` is i64 where %s is wanted" name.Parse.spelling (scalar_text wanted))
        name.Parse.at
  | Array_mismatch { at = name; wanted; found } ->
      Parse.refused_at
        (Printf.sprintf "`%s` is `%s[]` where `%s[]` is wanted" name.Parse.spelling (scalar_text found) (scalar_text wanted))
        name.Parse.at
  | Array_binding name ->
      Parse.refused_at
        (Printf.sprintf
           "`%s` is an array in a function or a loop; for now an array is a top-level const, since kava doesn't reclaim memory yet, so declare it at the top level and pass it in"
           name.Parse.spelling)
        name.Parse.at
  | Array_assigned name ->
      Parse.refused_at (Printf.sprintf "`%s` is an array; for now an array is never assigned again" name.Parse.spelling) name.Parse.at
  | Argument_count { at = name; wanted; found } ->
      let counted n = Printf.sprintf "%d argument%s" n (if n = 1 then "" else "s") in
      Parse.refused_at (Printf.sprintf "`%s` takes %s; this call passes %s" name.Parse.spelling (counted wanted) (counted found)) name.Parse.at

let line_start = "line "
let line_between = " "

module Walk_program_to_collect_the_text_of_every_message_it_writes = struct
  let rec step = function
    | Draw_line { x1 = _; y1 = _; x2 = _; y2 = _ } -> [ line_start; line_between ]
    | Expect { at; relation; actual = _; expected = _ } ->
        List.filter_map
          (function Text text -> Some text | Got | Expected -> None)
          (expect_message at relation)
    | If { condition = _; chosen; otherwise } -> List.concat_map statement chosen @ List.concat_map statement otherwise
    | Loop (While { condition = _; body }) -> List.concat_map looped body
    | Loop (Range { counter = _; limit = _; lo = _; hi = _; body; lengths = _; guard = _ }) -> List.concat_map looped body
    | Print _ | Assign _ | Assign_index _ | Assign_proved _ | Push _ | Run _ | Return _ -> []

  and looped = function Each s -> step s | Bind_each _ -> []

  and statement = function Step s -> step s | Bind _ -> []

  let top = function Statement s -> statement s | Set_global _ | Set_array_global _ -> []

  let walk { main; functions } =
    let distinct = List.fold_left (fun found text -> if List.mem text found then found else found @ [ text ]) [] in
    distinct
    @@ List.map trap_text traps
    @ List.concat_map top main
    @ List.concat_map
        (function
          | Valued { id = _; body = Valued_returns_anywhere statements } -> List.concat_map statement statements
          | Valued { id = _; body = Valued_returns_at_end { statements; gives = _ } } -> List.concat_map statement statements
          | Void { id = _; body = Void_returns_anywhere statements } -> List.concat_map statement statements
          | Void { id = _; body = Void_returns_at_end statements } -> List.concat_map statement statements)
        functions
end

let texts = Walk_program_to_collect_the_text_of_every_message_it_writes.walk

let rec step_binds = function
  | If { condition = _; chosen; otherwise } -> binds chosen + binds otherwise
  | Loop (While { condition = _; body }) -> looped_binds body
  | Loop (Range { counter = _; limit = _; lo = _; hi = _; body; lengths = _; guard = _ }) -> 2 + looped_binds body
  | Print _ | Draw_line _ | Assign _ | Assign_index _ | Assign_proved _ | Push _ | Expect _ | Run _ | Return _ -> 0

and looped_binds body =
  List.fold_left (fun count item -> match item with Bind_each _ -> count + 1 | Each s -> count + step_binds s) 0 body

and statement_binds = function Bind _ -> 1 | Step s -> step_binds s

and binds statements = List.fold_left (fun count statement -> count + statement_binds statement) 0 statements

let main_statements main = List.filter_map (function Statement s -> Some s | Set_global _ | Set_array_global _ -> None) main

let main_locals { main; functions = _ } = binds (main_statements main)

let indexed_count = function
  | Lengths_of_its_body (Every_length_fixed held) -> List.length held
  | Lengths_of_its_body Some_length_may_change | Lengths_fixed_outside -> 0

let rec step_most_indexed = function
  | If { condition = _; chosen; otherwise } -> max (most_indexed chosen) (most_indexed otherwise)
  | Loop (While { condition = _; body }) -> looped_most_indexed body
  | Loop (Range { counter = _; limit = _; lo = _; hi = _; body; lengths; guard = _ }) -> max (indexed_count lengths) (looped_most_indexed body)
  | Print _ | Draw_line _ | Assign _ | Assign_index _ | Assign_proved _ | Push _ | Expect _ | Run _ | Return _ -> 0

and looped_most_indexed body =
  List.fold_left (fun most item -> match item with Bind_each _ -> most | Each s -> max most (step_most_indexed s)) 0 body

and most_indexed statements =
  List.fold_left (fun most statement -> match statement with Step s -> max most (step_most_indexed s) | Bind _ -> most) 0 statements

let main_most_indexed { main; functions = _ } = most_indexed (main_statements main)

let main_globals { main; functions = _ } =
  List.fold_left (fun count top -> match top with Set_global _ -> count + 1 | Set_array_global _ | Statement _ -> count) 0 main

let main_arrays { main; functions = _ } =
  List.filter_map
    (function
      | Set_array_global { global; elements } -> Some (Some_scalar (Array_global.scalar global), List.length elements)
      | Set_global _ | Statement _ -> None)
    main

let function_index = function
  | Valued { id; body = _ } -> Func.index id
  | Void { id; body = _ } -> Func.index id

let function_parameters = function
  | Valued { id; body = _ } -> Func.parameters id
  | Void { id; body = _ } -> Func.parameters id

let function_locals = function
  | Valued { id; body = Valued_returns_anywhere statements } -> List.length (Func.parameters id) + binds statements
  | Valued { id; body = Valued_returns_at_end { statements; gives = _ } } -> List.length (Func.parameters id) + binds statements
  | Void { id; body = Void_returns_anywhere statements } -> List.length (Func.parameters id) + binds statements
  | Void { id; body = Void_returns_at_end statements } -> List.length (Func.parameters id) + binds statements

let function_most_indexed = function
  | Valued { id = _; body = Valued_returns_anywhere statements } -> most_indexed statements
  | Valued { id = _; body = Valued_returns_at_end { statements; gives = _ } } -> most_indexed statements
  | Void { id = _; body = Void_returns_anywhere statements } -> most_indexed statements
  | Void { id = _; body = Void_returns_at_end statements } -> most_indexed statements

type counter = Unproved of integer_valued Local.t | Proved : 'k Proof.t -> counter

let counter_local = function Unproved local -> local | Proved proof -> Proof.counter proof

type binding =
  | Bound_let : 'k Local.t -> binding
  | Bound_const : 'k Local.t -> binding
  | Bound_counter : counter -> binding
  | Bound_global : 'k Global.t -> binding
  | Bound_array_global : 'k Array_global.t -> binding
  | Bound_array_parameter : 'k Array_local.t -> binding
  | Bound_function : 'k scalar Func.t -> binding
  | Bound_void : unit Func.t -> binding
  | Bound_print : ending -> binding
  | Bound_line : binding
  | Bound_builtin : builtin -> binding

and builtin = Takes_sqrt | Converts_to_f64 | Widens_to of integer | Rounds_to_i64 of rounding

type some_local = Some_local : 'k Local.t -> some_local
type touch = Changes_length | Indexes of some_held

let builtin_scalar = function
  | Takes_sqrt | Converts_to_f64 -> Some_scalar F64_scalar
  | Widens_to wider -> Some_scalar (Integer_scalar wider)
  | Rounds_to_i64 _ -> Some_scalar i64_scalar

type ('returns, 'k) returning = {
  value : (string * binding) list -> Parse.position -> Parse.expr -> ('returns, refusal) result;
  nothing : Parse.position -> ('returns, refusal) result;
  values : 'returns -> 'k expr list;
}

let ( let* ) = Result.bind
let lookup scope name = List.assoc_opt name.Parse.spelling scope

let rec operand_type scope = function
  | Parse.Integer _ -> None
  | Parse.F64_literal _ -> Some (Some_scalar F64_scalar)
  | Parse.Negated { at = _; operand } -> operand_type scope operand
  | Parse.Variable name -> (
      match lookup scope name with
      | Some (Bound_let local) -> Some (Some_scalar (Local.scalar local))
      | Some (Bound_const local) -> Some (Some_scalar (Local.scalar local))
      | Some (Bound_counter counter) -> Some (Some_scalar (Local.scalar (counter_local counter)))
      | Some (Bound_global global) -> Some (Some_scalar (Global.scalar global))
      | Some (Bound_array_global _ | Bound_array_parameter _ | Bound_function _ | Bound_void _ | Bound_print _ | Bound_line | Bound_builtin _) | None -> None)
  | Parse.Call { callee; arguments = _ } -> (
      match lookup scope callee with
      | Some (Bound_function func) -> Some (Some_scalar (Func.gives func))
      | Some (Bound_builtin builtin) -> Some (builtin_scalar builtin)
      | Some (Bound_void _) -> None
      | Some
          ( Bound_let _ | Bound_const _ | Bound_counter _ | Bound_global _ | Bound_array_global _ | Bound_array_parameter _
          | Bound_print _ | Bound_line )
      | None ->
          None)
  | Parse.Index { array; index = _ } -> (
      match lookup scope array with
      | Some (Bound_array_global global) -> Some (Some_scalar (Array_global.scalar global))
      | Some (Bound_array_parameter local) -> Some (Some_scalar (Array_local.scalar local))
      | Some (Bound_let _ | Bound_const _ | Bound_counter _ | Bound_global _ | Bound_function _ | Bound_void _ | Bound_print _ | Bound_line | Bound_builtin _)
      | None ->
          None)
  | Parse.Length _ -> Some (Some_scalar i64_scalar)
  | Parse.Grouped { at = _; grouped } -> expr_type scope grouped

and arithmetic_type scope = function
  | Parse.Operand o -> operand_type scope o
  | Parse.Binary { operator = _; at = _; left; right } -> (
      match arithmetic_type scope left with Some t -> Some t | None -> arithmetic_type scope right)

and expr_type scope = function
  | Parse.Arithmetic s -> arithmetic_type scope s
  | Parse.Choose { condition = _; chosen; otherwise } -> (
      match expr_type scope chosen with Some t -> Some t | None -> expr_type scope otherwise)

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
  | Some (Bound_let local) -> Error (Scalar_where_array { at = name.Parse.at; found = Some_scalar (Local.scalar local) })
  | Some (Bound_const local) -> Error (Scalar_where_array { at = name.Parse.at; found = Some_scalar (Local.scalar local) })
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

let operand_at = function
  | Parse.Integer { value = _; at } | Parse.F64_literal { value = _; at } | Parse.Negated { at; operand = _ } -> at
  | Parse.Variable name | Parse.Length name -> name.Parse.at
  | Parse.Call { callee; arguments = _ } -> callee.Parse.at
  | Parse.Index { array; index = _ } -> array.Parse.at
  | Parse.Grouped { at; grouped = _ } -> at

let rec arithmetic_at = function Parse.Operand o -> operand_at o | Parse.Binary { operator = _; at = _; left; right = _ } -> arithmetic_at left

let expr_at = function
  | Parse.Arithmetic s -> arithmetic_at s
  | Parse.Choose { condition = Parse.Compare (_, left, _); chosen = _; otherwise = _ } -> arithmetic_at left

let untyped attempt literal =
  let* _ = attempt in
  match literal with Some at -> Error (Untyped_literal at) | None -> attempt

let proved : type k. (string * binding) list -> k held -> Parse.arithmetic -> k Proof.t option =
 fun scope held -> function
  | Parse.Operand o -> (
      match bare o with
      | Parse.Variable name -> (
          match lookup scope name with
          | Some (Bound_counter (Proved proof)) -> (
              match same_held (Proof.held proof) held with Some Same -> Some proof | None -> None)
          | Some (Bound_counter (Unproved _))
          | Some
              ( Bound_let _ | Bound_const _ | Bound_global _ | Bound_array_global _ | Bound_array_parameter _ | Bound_function _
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

let rec operand : type k. (string * binding) list -> k scalar -> Parse.operand -> (k arithmetic, refusal) result =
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
      | Some (Bound_let local) -> read local
      | Some (Bound_const local) -> read local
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
      | Some (Bound_let _ | Bound_const _ | Bound_counter _ | Bound_global _ | Bound_array_global _ | Bound_array_parameter _)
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
  | Parse.Grouped { at = _; grouped = Parse.Choose { condition; chosen; otherwise } } ->
      let* condition = comparison scope condition in
      let* chosen = expr scope want chosen in
      let* otherwise = expr scope want otherwise in
      Ok (Operand (Chosen { condition; chosen; otherwise }))

and negation : type k. (string * binding) list -> k scalar -> Parse.position -> Parse.operand -> (k arithmetic, refusal) result =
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

and arithmetic : type k. (string * binding) list -> k scalar -> Parse.arithmetic -> (k arithmetic, refusal) result =
 fun scope want -> function
  | Parse.Operand o -> operand scope want o
  | Parse.Binary { operator; at; left; right } ->
      let* checked_operator = operator_of want at operator in
      let* left = arithmetic scope want left in
      let* () = match want with Integer_scalar _ -> divisor operator right | F64_scalar -> Ok () in
      let* right = arithmetic scope want right in
      Ok (Binary (checked_operator, left, right))

and expr : type k. (string * binding) list -> k scalar -> Parse.expr -> (k expr, refusal) result =
 fun scope want -> function
  | Parse.Arithmetic s ->
      let* s = arithmetic scope want s in
      Ok (Arithmetic s)
  | Parse.Choose { condition; chosen; otherwise } ->
      let* condition = comparison scope condition in
      let* chosen = expr scope want chosen in
      let* otherwise = expr scope want otherwise in
      Ok (Choose { condition; chosen; otherwise })

and comparison scope (Parse.Compare (relation, left, right)) =
  let* found = paired scope left right in
  match found with Paired (_, left, right) -> Ok (Compare (relation_of relation, left, right))

and paired scope left right =
  let typed : type k. k scalar -> (paired, refusal) result =
   fun want ->
    let* left = arithmetic scope want left in
    let* right = arithmetic scope want right in
    Ok (Paired (want, left, right))
  in
  match arithmetic_type scope left with
  | Some (Some_scalar want) -> typed want
  | None -> (
      match arithmetic_type scope right with
      | Some (Some_scalar want) -> typed want
      | None -> (
          match arithmetic_literal left with
          | Some at -> untyped (typed i64_scalar) (Some at)
          | None -> untyped (typed i64_scalar) (arithmetic_literal right)))

and declared : type k. (string * binding) list -> k scalar -> Parse.expr -> (k expr, refusal) result =
 fun scope want e ->
  match e with
  | Parse.Arithmetic s ->
      let* s = declared_arithmetic scope want s in
      Ok (Arithmetic s)
  | Parse.Choose { condition; chosen; otherwise } ->
      let* condition = comparison scope condition in
      let* chosen = declared scope want chosen in
      let* otherwise = declared scope want otherwise in
      Ok (Choose { condition; chosen; otherwise })

and declared_arithmetic : type k. (string * binding) list -> k scalar -> Parse.arithmetic -> (k arithmetic, refusal) result =
 fun scope want s ->
  let typed () = match arithmetic_type scope s with Some _ -> arithmetic scope want s | None -> untyped (arithmetic scope want s) (arithmetic_literal s) in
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
      | Parse.Grouped { at = _; grouped = Parse.Choose { condition; chosen; otherwise } } ->
          let* condition = comparison scope condition in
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

and builtin_call : type k. (string * binding) list -> k scalar -> Parse.name -> Parse.expr list -> builtin -> (k operand, refusal) result =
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
          | Some (Some_scalar (Integer_scalar _ as scalar)) ->
              let* argument = declared scope scalar argument in
              Ok (To_f64 argument)
          | Some (Some_scalar F64_scalar as found) -> Error (No_conversion { at = callee; found })
          | None ->
              let* argument = untyped (expr scope i64_scalar argument) (branch_literal argument) in
              Ok (To_f64 argument)))
  | Widens_to wider -> (
      match same_scalar (Integer_scalar wider) want with
      | None -> mismatch (Some_scalar (Integer_scalar wider))
      | Some Same -> (
          let* argument = one () in
          match expr_type scope argument with
          | Some (Some_scalar (Integer_scalar narrower as scalar)) ->
              if widens narrower wider then
                let* argument = declared scope scalar argument in
                Ok (Widened { argument; wider })
              else Error (No_conversion { at = callee; found = Some_scalar scalar })
          | Some (Some_scalar F64_scalar as found) -> Error (No_conversion { at = callee; found })
          | None ->
              let* argument = untyped (expr scope i64_scalar argument) (branch_literal argument) in
              Ok (Widened { argument; wider })))
  | Rounds_to_i64 rounding -> (
      match same_scalar i64_scalar want with
      | None -> mismatch (Some_scalar i64_scalar)
      | Some Same -> (
          let* argument = one () in
          match expr_type scope argument with
          | Some (Some_scalar (Integer_scalar _) as found) -> Error (No_conversion { at = callee; found })
          | Some (Some_scalar F64_scalar) | None ->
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

and array_argument : type k. (string * binding) list -> k scalar -> Parse.expr -> (k array_expr, refusal) result =
 fun scope wanted e ->
  let chosen_held condition chosen otherwise =
    let* condition = comparison scope condition in
    let* chosen = array_argument scope wanted chosen in
    let* otherwise = array_argument scope wanted otherwise in
    Ok (Choose_held { condition; chosen; otherwise })
  in
  let scalar () =
    let found = match expr_type scope e with Some found -> found | None -> Some_scalar i64_scalar in
    Error (Scalar_where_array { at = expr_at e; found })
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
              ( Bound_let _ | Bound_const _ | Bound_counter _ | Bound_global _ | Bound_function _ | Bound_void _ | Bound_print _ | Bound_line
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
  | Some (Some_scalar want) ->
      let* value = declared scope want e in
      Ok (Print { ending; value })
  | None ->
      let* value = untyped (expr scope i64_scalar e) (branch_literal e) in
      Ok (Print { ending; value }))

type 'returns finish = Finishes_with_return of 'returns | Returns_on_every_path | Can_reach_its_end

let rec step_finish = function
  | Return r -> Finishes_with_return r
  | If { condition = _; chosen; otherwise } ->
      if statements_return chosen && statements_return otherwise then Returns_on_every_path else Can_reach_its_end
  | Print _ | Draw_line _ | Assign _ | Assign_index _ | Assign_proved _ | Push _ | Expect _ | Run _ | Loop _ -> Can_reach_its_end

and step_returns s = match step_finish s with Finishes_with_return _ | Returns_on_every_path -> true | Can_reach_its_end -> false

and statements_return statements = latest_statement_returns (List.rev statements)

and statement_returns = function Step s -> step_returns s | Bind _ -> false

and latest_statement_returns = function last :: _ -> statement_returns last | [] -> false

let latest_looped_returns = function Each last :: _ -> step_returns last | Bind_each _ :: _ | [] -> false
let looped_returns body = latest_looped_returns (List.rev body)

let step_at = function
  | Parse.Assign { target; value = _ } -> target.Parse.at
  | Parse.Assign_index { array; index = _; value = _ } -> array.Parse.at
  | Parse.Push { array; value = _ } -> array.Parse.at
  | Parse.Invoke { callee; arguments = _ } -> callee.Parse.at
  | Parse.Expect { at; relation = _; actual = _; expected = _ } -> at
  | Parse.If { at; condition = _; chosen = _; otherwise = _ } -> at
  | Parse.Return { at; value = _ } -> at
  | Parse.Return_nothing { at } -> at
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

module Walk_block_to_list_every_local_it_assigns = struct
  let rec step found = function
    | Assign { local; value = _ } -> Some_local local :: found
    | If { condition = _; chosen; otherwise } -> List.fold_left statement (List.fold_left statement found chosen) otherwise
    | Loop (While { condition = _; body }) -> List.fold_left looped found body
    | Loop (Range { counter = _; limit = _; lo = _; hi = _; body; lengths = _; guard = _ }) -> List.fold_left looped found body
    | Print _ | Draw_line _ | Assign_index _ | Assign_proved _ | Push _ | Expect _ | Run _ | Return _ -> found

  and looped found = function Bind_each _ -> found | Each s -> step found s

  and statement found = function Bind _ -> found | Step s -> step found s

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

let bind_scalar scope local { Parse.at = _; bound; typed; init } =
  let* found = bound_once scope bound typed init in
  match found with
  | Initialized (scalar, init) ->
      let id = Local.make local scalar in
      Ok (Some_local id, Store { local = id; init })

let bound_const = function Some_local local -> Bound_const local
let bound_let = function Some_local local -> Bound_let local

let bind scope local = function
  | Parse.Scalar_binding found -> bind_scalar scope local found
  | Parse.Array_binding { at = _; bound; element = _; elements = _ } -> Error (Array_binding bound)

let looped_at = function Parse.Const_each b -> binding_at b | Parse.Each s -> step_at s

let looped_of = function Bind store -> Bind_each store | Step s -> Each s
let statement_of = function Bind_each store -> Bind store | Each s -> Step s

module Walk_block_to_list_the_arrays_it_indexes_and_learn_whether_any_length_can_change = struct
  let rec operand : type k. k operand -> touch list = function
    | Constant _ | F64_constant _ | Read _ | Read_global _ | Length _ -> []
    | Sqrt argument -> expr argument
    | To_f64 argument -> expr argument
    | Rounded_to_i64 { argument; rounding = _ } -> expr argument
    | Negate negated -> arithmetic negated
    | Widened { argument; wider = _ } -> expr argument
    | Index_proved proof -> [ Indexes (Some_held (Proof.held proof)) ]
    | Index { held; index } -> Indexes (Some_held held) :: arithmetic index
    | Call { func = _; arguments } -> Changes_length :: List.concat_map argument arguments
    | Chosen { condition; chosen; otherwise } -> comparison condition @ expr chosen @ expr otherwise

  and argument = function
    | Scalar_argument { parameter = _; value } -> expr value
    | Array_argument { parameter = _; array } -> array_expr array

  and array_expr : type k. k array_expr -> touch list = function
    | Held _ -> []
    | Choose_held { condition; chosen; otherwise } -> comparison condition @ array_expr chosen @ array_expr otherwise

  and arithmetic : type k. k arithmetic -> touch list = function
    | Operand o -> operand o
    | Binary (_, left, right) -> arithmetic left @ arithmetic right

  and expr : type k. k expr -> touch list = function
    | Arithmetic s -> arithmetic s
    | Choose { condition; chosen; otherwise } -> comparison condition @ expr chosen @ expr otherwise

  and comparison = function Compare (_, left, right) -> arithmetic left @ arithmetic right

  let rec step values = function
    | Print { ending = _; value } -> expr value
    | Draw_line { x1; y1; x2; y2 } -> expr x1 @ expr y1 @ expr x2 @ expr y2
    | Assign { local = _; value } -> expr value
    | Assign_index { held; index; value } -> (Indexes (Some_held held) :: arithmetic index) @ expr value
    | Assign_proved { proof; value } -> Indexes (Some_held (Proof.held proof)) :: expr value
    | Push { held = _; value } -> expr value @ [ Changes_length ]
    | Expect { at = _; relation = _; actual; expected } -> arithmetic actual @ arithmetic expected
    | If { condition; chosen; otherwise } ->
        comparison condition @ List.concat_map (statement values) chosen @ List.concat_map (statement values) otherwise
    | Run { func = _; arguments } -> List.concat_map argument arguments @ [ Changes_length ]
    | Return r -> List.concat_map expr (values r)
    | Loop (While { condition; body }) -> comparison condition @ List.concat_map (looped values) body
    | Loop (Range { counter = _; limit = _; lo; hi; body; lengths = _; guard = _ }) ->
        arithmetic lo @ arithmetic hi @ List.concat_map (looped values) body

  and looped values = function Bind_each (Store { local = _; init }) -> expr init | Each s -> step values s

  and statement values = function Bind (Store { local = _; init }) -> expr init | Step s -> step values s

  let walk values ?gives statements =
    let touches = List.concat_map (statement values) statements @ match gives with Some given -> expr given | None -> [] in
    if List.exists (function Changes_length -> true | Indexes _ -> false) touches then Some_length_may_change
    else
      Every_length_fixed
        (List.fold_left
           (fun indexed held -> if List.exists (same_array held) indexed then indexed else indexed @ [ held ])
           []
           (List.filter_map (function Indexes held -> Some held | Changes_length -> None) touches))
end

let by_counter counter index =
  match index with
  | Operand (Read l) -> local_slot l = local_slot counter
  | Operand (Constant _ | Read_global _ | Length _ | Call _ | Index _ | Index_proved _ | Widened _ | Rounded_to_i64 _ | Negate _ | Chosen _) | Binary _ -> false

module Walk_loop_body_to_find_the_first_array_it_indexes_by_the_counter_without_a_proof = struct
  let rec operand : type k. integer_valued Local.t -> k operand -> some_held list =
   fun counter -> function
    | Constant _ | F64_constant _ | Read _ | Read_global _ | Length _ | Index_proved _ -> []
    | Sqrt argument -> expr counter argument
    | To_f64 argument -> expr counter argument
    | Rounded_to_i64 { argument; rounding = _ } -> expr counter argument
    | Negate negated -> arithmetic counter negated
    | Widened { argument; wider = _ } -> expr counter argument
    | Index { held; index } -> (if by_counter counter index then [ Some_held held ] else []) @ arithmetic counter index
    | Call { func = _; arguments } -> List.concat_map (argument counter) arguments
    | Chosen { condition; chosen; otherwise } -> comparison counter condition @ expr counter chosen @ expr counter otherwise

  and argument counter = function
    | Scalar_argument { parameter = _; value } -> expr counter value
    | Array_argument { parameter = _; array } -> array_expr counter array

  and array_expr : type k. integer_valued Local.t -> k array_expr -> some_held list =
   fun counter -> function
    | Held _ -> []
    | Choose_held { condition; chosen; otherwise } ->
        comparison counter condition @ array_expr counter chosen @ array_expr counter otherwise

  and arithmetic : type k. integer_valued Local.t -> k arithmetic -> some_held list =
   fun counter -> function
    | Operand o -> operand counter o
    | Binary (_, left, right) -> arithmetic counter left @ arithmetic counter right

  and expr : type k. integer_valued Local.t -> k expr -> some_held list =
   fun counter -> function
    | Arithmetic s -> arithmetic counter s
    | Choose { condition; chosen; otherwise } -> comparison counter condition @ expr counter chosen @ expr counter otherwise

  and comparison counter = function Compare (_, left, right) -> arithmetic counter left @ arithmetic counter right

  let rec step counter = function
    | Print { ending = _; value } -> expr counter value
    | Draw_line { x1; y1; x2; y2 } -> expr counter x1 @ expr counter y1 @ expr counter x2 @ expr counter y2
    | Assign { local = _; value } -> expr counter value
    | Push { held = _; value } -> expr counter value
    | Assign_index { held; index; value } ->
        (if by_counter counter index then [ Some_held held ] else []) @ arithmetic counter index @ expr counter value
    | Assign_proved { proof = _; value } -> expr counter value
    | Expect { at = _; relation = _; actual; expected } -> arithmetic counter actual @ arithmetic counter expected
    | If { condition; chosen; otherwise } ->
        comparison counter condition @ List.concat_map (statement counter) chosen @ List.concat_map (statement counter) otherwise
    | Run { func = _; arguments } -> List.concat_map (argument counter) arguments
    | Return _ -> []
    | Loop (While { condition; body }) -> comparison counter condition @ List.concat_map (looped counter) body
    | Loop (Range { counter = _; limit = _; lo; hi; body; lengths = _; guard = _ }) ->
        arithmetic counter lo @ arithmetic counter hi @ List.concat_map (looped counter) body

  and looped counter = function Bind_each (Store { local = _; init }) -> expr counter init | Each s -> step counter s

  and statement counter = function Bind (Store { local = _; init }) -> expr counter init | Step s -> step counter s

  let walk proof body =
    match List.filter (fun held -> not (same_array held (Some_held (Proof.held proof)))) (List.concat_map (looped (Proof.counter proof)) body) with
    | first :: _ -> Guarded_by (Guard.make proof first)
    | [] -> Unguarded
end

let guard_condition limit guard =
  match Guard.held guard with
  | Some_held held -> Compare (Greater_equal, Operand (Length held), Operand (Read limit))

let proving : type k. integer_valued Local.t -> some_held -> k held -> integer_valued arithmetic -> k Proof.t option =
 fun counter guarded held index ->
  match guarded with
  | Some_held guarded_held -> (
      match same_held held guarded_held with
      | Some Same -> if by_counter counter index then Some (Proof.make counter held) else None
      | None -> None)

module Walk_loop_body_to_prove_each_index_of_the_guarded_array_by_the_counter = struct
  let rec operand : type k. integer_valued Local.t -> some_held -> k operand -> k operand =
   fun counter guarded o ->
    match o with
    | Constant _ | F64_constant _ | Read _ | Read_global _ | Length _ | Index_proved _ -> o
    | Sqrt argument -> Sqrt (expr counter guarded argument)
    | To_f64 argument -> To_f64 (expr counter guarded argument)
    | Widened { argument; wider } -> Widened { argument = expr counter guarded argument; wider }
    | Rounded_to_i64 { argument; rounding } -> Rounded_to_i64 { argument = expr counter guarded argument; rounding }
    | Negate negated -> Negate (arithmetic counter guarded negated)
    | Index { held; index } -> (
        match proving counter guarded held index with
        | Some proof -> Index_proved proof
        | None -> Index { held; index = arithmetic counter guarded index })
    | Call { func; arguments } -> Call { func; arguments = List.map (argument counter guarded) arguments }
    | Chosen { condition; chosen; otherwise } ->
        Chosen { condition = comparison counter guarded condition; chosen = expr counter guarded chosen; otherwise = expr counter guarded otherwise }

  and argument counter guarded = function
    | Scalar_argument { parameter; value } -> Scalar_argument { parameter; value = expr counter guarded value }
    | Array_argument { parameter; array } -> Array_argument { parameter; array = array_expr counter guarded array }

  and array_expr : type k. integer_valued Local.t -> some_held -> k array_expr -> k array_expr =
   fun counter guarded chosen ->
    match chosen with
    | Held _ -> chosen
    | Choose_held { condition; chosen; otherwise } ->
        Choose_held
          {
            condition = comparison counter guarded condition;
            chosen = array_expr counter guarded chosen;
            otherwise = array_expr counter guarded otherwise;
          }

  and arithmetic : type k. integer_valued Local.t -> some_held -> k arithmetic -> k arithmetic =
   fun counter guarded -> function
    | Operand o -> Operand (operand counter guarded o)
    | Binary (operator, left, right) -> Binary (operator, arithmetic counter guarded left, arithmetic counter guarded right)

  and expr : type k. integer_valued Local.t -> some_held -> k expr -> k expr =
   fun counter guarded -> function
    | Arithmetic s -> Arithmetic (arithmetic counter guarded s)
    | Choose { condition; chosen; otherwise } ->
        Choose
          {
            condition = comparison counter guarded condition;
            chosen = expr counter guarded chosen;
            otherwise = expr counter guarded otherwise;
          }

  and comparison counter guarded = function
    | Compare (relation, left, right) -> Compare (relation, arithmetic counter guarded left, arithmetic counter guarded right)

  let rec step counter guarded = function
    | Print { ending; value } -> Print { ending; value = expr counter guarded value }
    | Draw_line { x1; y1; x2; y2 } ->
        Draw_line
          {
            x1 = expr counter guarded x1;
            y1 = expr counter guarded y1;
            x2 = expr counter guarded x2;
            y2 = expr counter guarded y2;
          }
    | Assign { local; value } -> Assign { local; value = expr counter guarded value }
    | Push { held; value } -> Push { held; value = expr counter guarded value }
    | Assign_index { held; index; value } -> (
        match proving counter guarded held index with
        | Some proof -> Assign_proved { proof; value = expr counter guarded value }
        | None -> Assign_index { held; index = arithmetic counter guarded index; value = expr counter guarded value })
    | Assign_proved { proof; value } -> Assign_proved { proof; value = expr counter guarded value }
    | Expect { at; relation; actual; expected } ->
        Expect { at; relation; actual = arithmetic counter guarded actual; expected = arithmetic counter guarded expected }
    | If { condition; chosen; otherwise } ->
        If
          {
            condition = comparison counter guarded condition;
            chosen = List.map (statement counter guarded) chosen;
            otherwise = List.map (statement counter guarded) otherwise;
          }
    | Run { func; arguments } -> Run { func; arguments = List.map (argument counter guarded) arguments }
    | Return _ as r -> r
    | Loop (While { condition; body }) ->
        Loop (While { condition = comparison counter guarded condition; body = List.map (looped counter guarded) body })
    | Loop (Range { counter = inner; limit; lo; hi; body; lengths; guard }) ->
        Loop
          (Range
             {
               counter = inner;
               limit;
               lo = arithmetic counter guarded lo;
               hi = arithmetic counter guarded hi;
               body = List.map (looped counter guarded) body;
               lengths;
               guard;
             })

  and looped counter guarded = function
    | Bind_each (Store { local; init }) -> Bind_each (Store { local; init = expr counter guarded init })
    | Each s -> Each (step counter guarded s)

  and statement counter guarded = function
    | Bind (Store { local; init }) -> Bind (Store { local; init = expr counter guarded init })
    | Step s -> Step (step counter guarded s)

  let walk counter guarded body = List.map (looped counter guarded) body
end

let guarded_loop ~limit guard body =
  (guard_condition limit guard, Walk_loop_body_to_prove_each_index_of_the_guarded_array_by_the_counter.walk (Guard.counter guard) (Guard.held guard) body)

let range_loop ~counter ~limit ~lo ~hi body =
  let one = match Local.scalar counter with Integer_scalar integer -> value_of integer 1L in
  let step = Each (Assign { local = counter; value = Arithmetic (Binary (Add, Operand (Read counter), Operand (Constant one))) }) in
  {
    set_counter = Store { local = counter; init = Arithmetic lo };
    set_limit = Store { local = limit; init = Arithmetic hi };
    condition = Compare (Less, Operand (Read counter), Operand (Read limit));
    body = (if looped_returns body then body else body @ [ step ]);
  }

module Walk_fixed_loop_body_to_mark_each_range_loop_inside_as_fixed_outside = struct
  let rec step = function
    | If { condition; chosen; otherwise } -> If { condition; chosen = List.map statement chosen; otherwise = List.map statement otherwise }
    | Loop (While { condition; body }) -> Loop (While { condition; body = List.map looped body })
    | Loop (Range { counter; limit; lo; hi; body; lengths = _; guard }) ->
        Loop (Range { counter; limit; lo; hi; body = List.map looped body; lengths = Lengths_fixed_outside; guard })
    | (Print _ | Draw_line _ | Assign _ | Assign_index _ | Assign_proved _ | Push _ | Expect _ | Run _ | Return _) as s -> s

  and looped = function Bind_each _ as b -> b | Each s -> Each (step s)

  and statement = function Bind _ as b -> b | Step s -> Step (step s)

  let walk body = List.map looped body
end

let never_negative value =
  match signedness (value_integer value) with Unsigned -> true | Signed -> Int64.compare (value_bits value) 0L >= 0

let proof_of counter lo hi =
  match (lo, hi) with
  | Operand (Length _), Operand (Length held) -> Proved (Proof.make counter held)
  | Operand (Constant value), Operand (Length held) -> if never_negative value then Proved (Proof.make counter held) else Unproved counter
  | Operand (Constant _ | Length _), Operand (Constant _ | Read _ | Read_global _ | Call _ | Index _ | Index_proved _ | Widened _ | Rounded_to_i64 _ | Negate _ | Chosen _)
  | Operand (Constant _ | Length _), Binary _
  | Operand (Read _ | Read_global _ | Call _ | Index _ | Index_proved _ | Widened _ | Rounded_to_i64 _ | Negate _ | Chosen _), (Operand _ | Binary _)
  | Binary _, (Operand _ | Binary _) ->
      Unproved counter

let range_with_lengths_and_guard values ~counter ~limit ~lo ~hi range_proof body =
  let lengths = Lengths_of_its_body (Walk_block_to_list_the_arrays_it_indexes_and_learn_whether_any_length_can_change.walk values (List.map statement_of body)) in
  let body =
    match lengths with
    | Lengths_of_its_body (Every_length_fixed _) -> Walk_fixed_loop_body_to_mark_each_range_loop_inside_as_fixed_outside.walk body
    | Lengths_of_its_body Some_length_may_change | Lengths_fixed_outside -> body
  in
  let guard = match range_proof with Proved proof -> Walk_loop_body_to_find_the_first_array_it_indexes_by_the_counter_without_a_proof.walk proof body | Unproved _ -> Unguarded in
  Range { counter; limit; lo; hi; body; lengths; guard }

let function_body_lengths f =
  let walk = Walk_block_to_list_the_arrays_it_indexes_and_learn_whether_any_length_can_change.walk in
  match f with
  | Valued { id = _; body = Valued_returns_anywhere statements } -> walk (fun value -> [ value ]) statements
  | Valued { id = _; body = Valued_returns_at_end { statements; gives } } -> walk never ~gives statements
  | Void { id = _; body = Void_returns_anywhere statements } -> walk (fun () -> []) statements
  | Void { id = _; body = Void_returns_at_end statements } -> walk never statements

let rec step scope returning local = function
  | Parse.If { at = _; condition; chosen; otherwise } ->
      let* condition = comparison scope condition in
      let* chosen, local = steps scope returning local [] chosen in
      let* otherwise, local = steps scope returning local [] otherwise in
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
        | Some (Bound_let _ | Bound_const _ | Bound_counter _ | Bound_global _ | Bound_array_global _ | Bound_array_parameter _)
        | None ->
            Error (Unknown_function callee)
      in
      Ok (found, local)
  | Parse.Expect { at; relation; actual; expected } ->
      let* found =
        match arithmetic_type scope actual with
        | None ->
            let* _ = untyped (arithmetic scope i64_scalar actual) (arithmetic_literal actual) in
            Error (Untyped_literal at)
        | Some (Some_scalar want) ->
            let* actual = arithmetic scope want actual in
            let* expected = declared_arithmetic scope want expected in
            Ok (Expect { at = position_of at; relation = relation_of relation; actual; expected })
      in
      Ok (found, local)
  | Parse.Assign { target; value } ->
      let* found =
        match lookup scope target with
        | Some (Bound_let local) ->
            let* value = declared scope (Local.scalar local) value in
            Ok (Assign { local; value })
        | Some (Bound_array_global _ | Bound_array_parameter _) -> Error (Array_assigned target)
        | Some (Bound_const _ | Bound_counter _ | Bound_global _ | Bound_function _ | Bound_void _ | Bound_print _ | Bound_line | Bound_builtin _) ->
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

and steps scope returning local acc = function
  | [] -> Ok (List.rev acc, local)
  | found :: rest -> (
      if latest_statement_returns acc then Error (Unreachable (step_at found))
      else
        let* found, local = step scope returning local found in
        steps scope returning local (Step found :: acc) rest)

and loop scope returning local = function
  | Parse.While { at = _; condition; body } ->
      let* condition = comparison scope condition in
      let* body, local = looped_body scope returning local body in
      Ok (While { condition; body }, local)
  | Parse.Range { counter = named; lo = low; hi = high; body } -> (
      if Option.is_some (lookup scope named) then Error (Bound_twice named)
      else
        match (match arithmetic_type scope low with Some found -> Some found | None -> arithmetic_type scope high) with
        | Some (Some_scalar F64_scalar) -> Error (Range_f64_bounds (arithmetic_at low))
        | Some (Some_scalar (Integer_scalar _)) | None -> (
            let* found = paired scope low high in
            match found with
            | Paired (F64_scalar, _, _) -> Error (Range_f64_bounds (arithmetic_at low))
            | Paired ((Integer_scalar _ as scalar), lo, hi) ->
                let counter = Local.make local scalar in
                let limit = Local.make (local + 1) scalar in
                let range_proof = proof_of counter lo hi in
                let* body, local = looped_body ((named.Parse.spelling, Bound_counter range_proof) :: scope) returning (local + 2) body in
                Ok (range_with_lengths_and_guard returning.values ~counter ~limit ~lo ~hi range_proof body, local)))

and looped_body scope returning local body =
  let rec go scope local acc = function
    | [] -> Ok (List.rev acc, local)
    | found :: rest -> (
        if latest_looped_returns acc then Error (Unreachable (looped_at found))
        else
          match found with
          | Parse.Const_each b ->
              let* id, store = bind scope local b in
              go (((binding_name b).Parse.spelling, bound_const id) :: scope) (local + 1) (Bind_each store :: acc) rest
          | Parse.Each s ->
              let* s, local = step scope returning local s in
              go scope local (Each s :: acc) rest)
  in
  go scope local [] body

let statement scope returning local = function
  | Parse.Const b ->
      let* id, store = bind scope local b in
      Ok (((binding_name b).Parse.spelling, bound_const id) :: scope, local + 1, Bind store, None)
  | Parse.Let ({ Parse.at = _; bound; typed = _; init = _ } as found) ->
      let* id, store = bind_scalar scope local found in
      Ok ((bound.Parse.spelling, bound_let id) :: scope, local + 1, Bind store, Some (bound, id))
  | Parse.Step found ->
      let* found, local = step scope returning local found in
      Ok (scope, local, Step found, None)
  | Parse.Function { named; parameters = _; gives = _; body = _ } -> Error (Nested_function named)

let block scope returning local body =
  let rec go scope local acc lets = function
    | [] -> Ok (List.rev acc, List.rev lets)
    | found :: rest -> (
        if latest_statement_returns acc then Error (Unreachable (statement_at found))
        else
          let* scope, local, found, bound = statement scope returning local found in
          go scope local (found :: acc) (Option.to_list bound @ lets) rest)
  in
  let* body, lets = go scope local [] [] body in
  let* () = assigned lets (Walk_block_to_list_every_local_it_assigns.walk body) in
  Ok body

let rec each_rebuilt rebuilt = function
  | [] -> Some []
  | found :: rest -> (
      match rebuilt found with
      | Some found -> Option.map (fun rest -> found :: rest) (each_rebuilt rebuilt rest)
      | None -> None)

module Walk_function_body_to_retype_it_as_returning_nothing_if_it_holds_no_return = struct
  let rec step : 'returns step -> nothing step option = function
    | Print { ending; value } -> Some (Print { ending; value })
    | Draw_line { x1; y1; x2; y2 } -> Some (Draw_line { x1; y1; x2; y2 })
    | Assign { local; value } -> Some (Assign { local; value })
    | Assign_index { held; index; value } -> Some (Assign_index { held; index; value })
    | Assign_proved { proof; value } -> Some (Assign_proved { proof; value })
    | Push { held; value } -> Some (Push { held; value })
    | Expect { at; relation; actual; expected } -> Some (Expect { at; relation; actual; expected })
    | Run { func; arguments } -> Some (Run { func; arguments })
    | Return _ -> None
    | If { condition; chosen; otherwise } -> (
        match (each_rebuilt statement chosen, each_rebuilt statement otherwise) with
        | Some chosen, Some otherwise -> Some (If { condition; chosen; otherwise })
        | None, (Some _ | None) | Some _, None -> None)
    | Loop (While { condition; body }) -> Option.map (fun body -> Loop (While { condition; body })) (each_rebuilt looped body)
    | Loop (Range { counter; limit; lo; hi; body; lengths; guard }) ->
        Option.map (fun body -> Loop (Range { counter; limit; lo; hi; body; lengths; guard })) (each_rebuilt looped body)

  and looped : 'returns looped -> nothing looped option = function
    | Bind_each found -> Some (Bind_each found)
    | Each s -> Option.map (fun s -> Each s) (step s)

  and statement : 'returns statement -> nothing statement option = function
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
  | Bound_let _ | Bound_const _ | Bound_counter _ | Bound_array_parameter _ -> false

let rec bound_parameters scope = function
  | [] -> Ok scope
  | ({ Parse.bound; takes = _ }, parameter) :: rest ->
      if Option.is_some (lookup scope bound) then Error (Bound_twice bound)
      else
        let binding =
          match parameter with Scalar_parameter local -> Bound_const local | Array_parameter local -> Bound_array_parameter local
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
    | Parse.Choose { condition; chosen; otherwise } -> comparison condition @ expr chosen @ expr otherwise

  and comparison (Parse.Compare (_, left, right)) = arithmetic left @ arithmetic right

  let rec step = function
    | Parse.Assign { target; value } -> target.Parse.spelling :: expr value
    | Parse.Assign_index { array; index; value } -> (array.Parse.spelling :: arithmetic index) @ expr value
    | Parse.Push { array; value } -> array.Parse.spelling :: expr value
    | Parse.Invoke { callee; arguments } -> callee.Parse.spelling :: List.concat_map expr arguments
    | Parse.Expect { at = _; relation = _; actual; expected } -> arithmetic actual @ arithmetic expected
    | Parse.If { at = _; condition; chosen; otherwise } -> comparison condition @ List.concat_map step chosen @ List.concat_map step otherwise
    | Parse.Return { at = _; value } -> expr value
    | Parse.Return_nothing { at = _ } -> []
    | Parse.Loop (Parse.While { at = _; condition; body }) -> comparison condition @ List.concat_map looped body
    | Parse.Loop (Parse.Range { counter; lo; hi; body }) ->
        (counter.Parse.spelling :: arithmetic lo) @ arithmetic hi @ List.concat_map looped body

  and looped = function Parse.Const_each b -> statement (Parse.Const b) | Parse.Each s -> step s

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
  scope : (string * binding) list;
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
              match List.rev body with
              | Step last :: earlier -> (
                  match step_finish last with
                  | Finishes_with_return gives -> (
                      match Walk_function_body_to_retype_it_as_returning_nothing_if_it_holds_no_return.walk (List.rev earlier) with
                      | Some statements -> Ok (Valued_returns_at_end { statements; gives })
                      | None -> Ok (Valued_returns_anywhere body))
                  | Returns_on_every_path -> Ok (Valued_returns_anywhere body)
                  | Can_reach_its_end -> Error (Missing_return named))
              | Bind _ :: _ | [] -> Error (Missing_return named)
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
              match List.rev body with
              | Step last :: earlier -> (
                  match step_finish last with Finishes_with_return () -> List.rev earlier | Returns_on_every_path | Can_reach_its_end -> body)
              | Bind _ :: _ | [] -> body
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

type call_lists = { from_main : int list; from_each_function : int list list }

module Walk_program_to_list_the_functions_called_by_main_and_by_each_function = struct
  let rec operand : type k. k operand -> int list = function
    | Constant _ | F64_constant _ | Read _ | Read_global _ | Index_proved _ | Length _ -> []
    | Call { func; arguments } -> Func.index func :: List.concat_map argument arguments
    | Index { held = _; index } -> arithmetic index
    | Sqrt argument -> expr argument
    | To_f64 argument -> expr argument
    | Widened { argument; wider = _ } -> expr argument
    | Rounded_to_i64 { argument; rounding = _ } -> expr argument
    | Negate negated -> arithmetic negated
    | Chosen { condition; chosen; otherwise } -> comparison condition @ expr chosen @ expr otherwise

  and argument = function
    | Scalar_argument { parameter = _; value } -> expr value
    | Array_argument { parameter = _; array } -> array_expr array

  and array_expr : type k. k array_expr -> int list = function
    | Held _ -> []
    | Choose_held { condition; chosen; otherwise } -> comparison condition @ array_expr chosen @ array_expr otherwise

  and arithmetic : type k. k arithmetic -> int list = function
    | Operand o -> operand o
    | Binary (_, left, right) -> arithmetic left @ arithmetic right

  and expr : type k. k expr -> int list = function
    | Arithmetic s -> arithmetic s
    | Choose { condition; chosen; otherwise } -> comparison condition @ expr chosen @ expr otherwise

  and comparison = function Compare (_, left, right) -> arithmetic left @ arithmetic right

  let rec step values = function
    | Print { ending = _; value } -> expr value
    | Draw_line { x1; y1; x2; y2 } -> expr x1 @ expr y1 @ expr x2 @ expr y2
    | Assign { local = _; value } -> expr value
    | Assign_index { held = _; index; value } -> arithmetic index @ expr value
    | Assign_proved { proof = _; value } -> expr value
    | Push { held = _; value } -> expr value
    | Expect { at = _; relation = _; actual; expected } -> arithmetic actual @ arithmetic expected
    | If { condition; chosen; otherwise } ->
        comparison condition @ List.concat_map (statement values) chosen @ List.concat_map (statement values) otherwise
    | Run { func; arguments } -> Func.index func :: List.concat_map argument arguments
    | Return r -> List.concat_map expr (values r)
    | Loop (While { condition; body }) -> comparison condition @ List.concat_map (looped values) body
    | Loop (Range { counter = _; limit = _; lo; hi; body; lengths = _; guard = _ }) ->
        arithmetic lo @ arithmetic hi @ List.concat_map (looped values) body

  and looped values = function Bind_each (Store { local = _; init }) -> expr init | Each s -> step values s

  and statement values = function Bind (Store { local = _; init }) -> expr init | Step s -> step values s

  let top = function
    | Set_global { global = _; init } -> expr init
    | Set_array_global { global = _; elements } -> List.concat_map expr elements
    | Statement s -> statement never s

  let walk ({ functions; main } : checked) =
    {
      from_main = List.concat_map top main;
      from_each_function =
        List.map
          (function
            | Valued { id = _; body = Valued_returns_anywhere statements } -> List.concat_map (statement (fun value -> [ value ])) statements
            | Valued { id = _; body = Valued_returns_at_end { statements; gives } } -> List.concat_map (statement never) statements @ expr gives
            | Void { id = _; body = Void_returns_anywhere statements } -> List.concat_map (statement (fun () -> [])) statements
            | Void { id = _; body = Void_returns_at_end statements } -> List.concat_map (statement never) statements)
          functions;
    }
end

let reached calls roots =
  let rec reach found = function
    | [] -> found
    | index :: rest -> if List.mem index found then reach found rest else reach (found @ [ index ]) (List.nth calls.from_each_function index @ rest)
  in
  reach [] roots

let calls_itself calls index = List.mem index (List.nth calls.from_each_function index)

let below_recursion calls = reached calls (List.filter (calls_itself calls) (List.init (List.length calls.from_each_function) Fun.id))

module Walk_block_to_count_the_operations_it_does = struct
  let total count items = List.fold_left (fun sum item -> sum + count item) 0 items

  let rec operand : type k. k operand -> int = function
    | Constant _ | F64_constant _ | Read _ | Read_global _ -> 0
    | Index_proved _ | Length _ -> 1
    | Call { func = _; arguments } -> 1 + total argument arguments
    | Index { held = _; index } -> 1 + arithmetic index
    | Sqrt argument -> 1 + expr argument
    | To_f64 argument -> 1 + expr argument
    | Widened { argument; wider = _ } -> 1 + expr argument
    | Rounded_to_i64 { argument; rounding = _ } -> 1 + expr argument
    | Negate negated -> 1 + arithmetic negated
    | Chosen { condition; chosen; otherwise } -> comparison condition + expr chosen + expr otherwise

  and argument = function
    | Scalar_argument { parameter = _; value } -> expr value
    | Array_argument { parameter = _; array } -> array_expr array

  and array_expr : type k. k array_expr -> int = function
    | Held _ -> 0
    | Choose_held { condition; chosen; otherwise } -> comparison condition + array_expr chosen + array_expr otherwise

  and arithmetic : type k. k arithmetic -> int = function
    | Operand o -> operand o
    | Binary (_, left, right) -> 1 + arithmetic left + arithmetic right

  and expr : type k. k expr -> int = function
    | Arithmetic s -> arithmetic s
    | Choose { condition; chosen; otherwise } -> comparison condition + expr chosen + expr otherwise

  and comparison = function Compare (_, left, right) -> 1 + arithmetic left + arithmetic right

  let rec step : nothing step -> int = function
    | Print { ending = _; value } -> 1 + expr value
    | Draw_line { x1; y1; x2; y2 } -> 1 + expr x1 + expr y1 + expr x2 + expr y2
    | Assign { local = _; value } -> 1 + expr value
    | Assign_index { held = _; index; value } -> 2 + arithmetic index + expr value
    | Assign_proved { proof = _; value } -> 2 + expr value
    | Push { held = _; value } -> 1 + expr value
    | Expect { at = _; relation = _; actual; expected } -> 1 + arithmetic actual + arithmetic expected
    | If { condition; chosen; otherwise } -> comparison condition + total statement chosen + total statement otherwise
    | Run { func = _; arguments } -> 1 + total argument arguments
    | Return _ -> .
    | Loop (While { condition; body }) -> 1 + comparison condition + total looped body
    | Loop (Range { counter = _; limit = _; lo; hi; body; lengths = _; guard = _ }) -> 1 + arithmetic lo + arithmetic hi + total looped body

  and looped = function Bind_each (Store { local = _; init }) -> expr init | Each s -> step s

  and statement = function Bind (Store { local = _; init }) -> expr init | Step s -> step s

  let walk body = total statement body
end

let most_operations_inlined = 45

type callers_frame = { slot : int -> int; first_free : int }

let callers_frame base arguments =
  let parameter_count = List.length arguments in
  let starts, scalars =
    List.fold_left
      (fun (starts, scalars) argument ->
        match argument with
        | Scalar_argument _ -> (starts @ [ base + scalars ], scalars + 1)
        | Array_argument _ -> (starts @ [ base + scalars ], scalars))
      ([], 0) arguments
  in
  let starts = Array.of_list starts in
  { slot = (fun slot -> if slot < parameter_count then starts.(slot) else base + scalars + slot - parameter_count); first_free = base + scalars }

module Walk_callee_body_to_renumber_its_locals_into_the_callers_frame_and_swap_its_array_parameters_for_the_arguments = struct
  type renaming = { slot : int -> int; arguments : argument list }

  let renamed_local renaming local = Local.make (renaming.slot (local_slot local)) (Local.scalar local)

  let held : type k. renaming -> k held -> k held =
   fun renaming found ->
    match found with
    | Global_held _ -> found
    | Local_held parameter -> (
        let scalar = Array_local.scalar parameter in
        match List.nth renaming.arguments (array_local_slot parameter) with
        | Array_argument { parameter = _; array = Held argument } -> (
            match same_scalar (held_scalar argument) scalar with Some Same -> argument | None -> found)
        | Array_argument { parameter = _; array = Choose_held _ } | Scalar_argument _ -> found)

  let proof renaming found = Proof.make (renamed_local renaming (Proof.counter found)) (held renaming (Proof.held found))

  let rec operand : type k. renaming -> k operand -> k operand =
   fun renaming o ->
    match o with
    | Constant _ | F64_constant _ | Read_global _ -> o
    | Read local -> Read (renamed_local renaming local)
    | Call { func; arguments } -> Call { func; arguments = List.map (argument renaming) arguments }
    | Index { held = found; index } -> Index { held = held renaming found; index = arithmetic renaming index }
    | Index_proved found -> Index_proved (proof renaming found)
    | Length found -> Length (held renaming found)
    | Sqrt argument -> Sqrt (expr renaming argument)
    | To_f64 argument -> To_f64 (expr renaming argument)
    | Widened { argument; wider } -> Widened { argument = expr renaming argument; wider }
    | Rounded_to_i64 { argument; rounding } -> Rounded_to_i64 { argument = expr renaming argument; rounding }
    | Negate negated -> Negate (arithmetic renaming negated)
    | Chosen { condition; chosen; otherwise } ->
        Chosen { condition = comparison renaming condition; chosen = expr renaming chosen; otherwise = expr renaming otherwise }

  and argument renaming = function
    | Scalar_argument { parameter; value } -> Scalar_argument { parameter; value = expr renaming value }
    | Array_argument { parameter; array } -> Array_argument { parameter; array = array_expr renaming array }

  and array_expr : type k. renaming -> k array_expr -> k array_expr =
   fun renaming -> function
    | Held found -> Held (held renaming found)
    | Choose_held { condition; chosen; otherwise } ->
        Choose_held { condition = comparison renaming condition; chosen = array_expr renaming chosen; otherwise = array_expr renaming otherwise }

  and arithmetic : type k. renaming -> k arithmetic -> k arithmetic =
   fun renaming -> function
    | Operand o -> Operand (operand renaming o)
    | Binary (operator, left, right) -> Binary (operator, arithmetic renaming left, arithmetic renaming right)

  and expr : type k. renaming -> k expr -> k expr =
   fun renaming -> function
    | Arithmetic s -> Arithmetic (arithmetic renaming s)
    | Choose { condition; chosen; otherwise } ->
        Choose { condition = comparison renaming condition; chosen = expr renaming chosen; otherwise = expr renaming otherwise }

  and comparison renaming = function
    | Compare (relation, left, right) -> Compare (relation, arithmetic renaming left, arithmetic renaming right)

  let stored renaming = function Store { local; init } -> Store { local = renamed_local renaming local; init = expr renaming init }

  let rec step renaming : nothing step -> nothing step = function
    | Print { ending; value } -> Print { ending; value = expr renaming value }
    | Draw_line { x1; y1; x2; y2 } -> Draw_line { x1 = expr renaming x1; y1 = expr renaming y1; x2 = expr renaming x2; y2 = expr renaming y2 }
    | Assign { local; value } -> Assign { local = renamed_local renaming local; value = expr renaming value }
    | Assign_index { held = found; index; value } ->
        Assign_index { held = held renaming found; index = arithmetic renaming index; value = expr renaming value }
    | Assign_proved { proof = found; value } -> Assign_proved { proof = proof renaming found; value = expr renaming value }
    | Push { held = found; value } -> Push { held = held renaming found; value = expr renaming value }
    | Expect { at; relation; actual; expected } -> Expect { at; relation; actual = arithmetic renaming actual; expected = arithmetic renaming expected }
    | If { condition; chosen; otherwise } ->
        If { condition = comparison renaming condition; chosen = List.map (statement renaming) chosen; otherwise = List.map (statement renaming) otherwise }
    | Run { func; arguments } -> Run { func; arguments = List.map (argument renaming) arguments }
    | Return _ -> .
    | Loop (While { condition; body }) -> Loop (While { condition = comparison renaming condition; body = List.map (looped renaming) body })
    | Loop (Range { counter; limit; lo; hi; body; lengths = _; guard = _ }) ->
        let counter = renamed_local renaming counter and lo = arithmetic renaming lo and hi = arithmetic renaming hi in
        Loop
          (range_with_lengths_and_guard never ~counter ~limit:(renamed_local renaming limit) ~lo ~hi (proof_of counter lo hi)
             (List.map (looped renaming) body))

  and looped renaming = function Bind_each store -> Bind_each (stored renaming store) | Each s -> Each (step renaming s)

  and statement renaming = function Bind store -> Bind (stored renaming store) | Step s -> Step (step renaming s)

  let walk renaming body = List.map (statement renaming) body
end

type returned = Returns_value : 'k expr -> returned | Returns_nothing
type callee = { statements : nothing statement list; returned : returned }
type inlining = { callees : (int * callee) list }

let callee_body parameter_count { statements; returned } =
  match returned with
  | Returns_value gives -> statements @ [ Bind (Store { local = Local.make (parameter_count + binds statements) (expr_scalar gives); init = gives }) ]
  | Returns_nothing -> statements

type 'a found =
  | Clear
  | Blocked
  | Calls : {
      statements : nothing statement list;
      gives : 'j expr;
      arguments : argument list;
      scalar : 'k scalar;
      rebuilt : 'k operand -> 'a;
    }
      -> 'a found
  | Runs of { callee : callee; arguments : argument list }

let found_map : type a b. (a -> b) -> a found -> b found =
 fun rebuild -> function
  | Clear -> Clear
  | Blocked -> Blocked
  | Calls { statements; gives; arguments; scalar; rebuilt } -> Calls { statements; gives; arguments; scalar; rebuilt = (fun o -> rebuild (rebuilt o)) }
  | Runs { callee; arguments } -> Runs { callee; arguments }

let first_found searches =
  List.fold_left (fun found search -> match found with Clear -> search () | Blocked | Calls _ | Runs _ -> found) Clear searches

let clear_as_blocked = function Clear -> Blocked | (Blocked | Calls _ | Runs _) as found -> found

let arrays_held arguments =
  List.for_all
    (function
      | Scalar_argument _ | Array_argument { parameter = _; array = Held _ } -> true
      | Array_argument { parameter = _; array = Choose_held _ } -> false)
    arguments

module Walk_statement_to_find_the_call_it_does_first = struct
  let rec operand : type k. inlining -> k operand -> k operand found =
   fun inlining o ->
    match o with
    | Constant _ | F64_constant _ | Read _ | Read_global _ -> Clear
    | Index_proved _ | Length _ | Chosen _ -> Blocked
    | Call { func; arguments } -> (
        match List.assoc_opt (Func.index func) inlining.callees with
        | Some { statements; returned = Returns_value gives } when arrays_held arguments ->
            Calls { statements; gives; arguments; scalar = Func.gives func; rebuilt = (fun o -> o) }
        | Some { statements = _; returned = Returns_value _ | Returns_nothing } | None ->
            clear_as_blocked (found_map (fun arguments -> Call { func; arguments }) (argument_list inlining arguments)))
    | Index { held; index } -> clear_as_blocked (found_map (fun index -> Index { held; index }) (arithmetic inlining index))
    | Sqrt argument -> clear_as_blocked (found_map (fun argument -> Sqrt argument) (expr inlining argument))
    | To_f64 argument -> clear_as_blocked (found_map (fun argument -> To_f64 argument) (expr inlining argument))
    | Widened { argument; wider } -> clear_as_blocked (found_map (fun argument -> Widened { argument; wider }) (expr inlining argument))
    | Rounded_to_i64 { argument; rounding } ->
        clear_as_blocked (found_map (fun argument -> Rounded_to_i64 { argument; rounding }) (expr inlining argument))
    | Negate negated -> clear_as_blocked (found_map (fun negated -> Negate negated) (arithmetic inlining negated))

  and argument_list inlining arguments =
    first_found
      (List.mapi
         (fun position found () ->
           found_map (fun found -> List.mapi (fun other unchanged -> if other = position then found else unchanged) arguments) (argument inlining found))
         arguments)

  and argument inlining = function
    | Scalar_argument { parameter; value } -> found_map (fun value -> Scalar_argument { parameter; value }) (expr inlining value)
    | Array_argument { parameter; array } -> found_map (fun array -> Array_argument { parameter; array }) (array_expr array)

  and array_expr : type k. k array_expr -> k array_expr found = function Held _ -> Clear | Choose_held _ -> Blocked

  and arithmetic : type k. inlining -> k arithmetic -> k arithmetic found =
   fun inlining -> function
    | Operand o -> found_map (fun o -> Operand o) (operand inlining o)
    | Binary (operator, left, right) ->
        clear_as_blocked
          (first_found
             [ (fun () -> found_map (fun left -> Binary (operator, left, right)) (arithmetic inlining left));
               (fun () -> found_map (fun right -> Binary (operator, left, right)) (arithmetic inlining right)) ])

  and expr : type k. inlining -> k expr -> k expr found =
   fun inlining -> function
    | Arithmetic s -> found_map (fun s -> Arithmetic s) (arithmetic inlining s)
    | Choose _ -> Blocked

  and comparison inlining = function
    | Compare (relation, left, right) ->
        clear_as_blocked
          (first_found
             [ (fun () -> found_map (fun left -> Compare (relation, left, right)) (arithmetic inlining left));
               (fun () -> found_map (fun right -> Compare (relation, left, right)) (arithmetic inlining right)) ])

  let step inlining : nothing step -> nothing step found = function
    | Print { ending; value } -> found_map (fun value -> Print { ending; value }) (expr inlining value)
    | Draw_line { x1; y1; x2; y2 } ->
        first_found
          [ (fun () -> found_map (fun x1 -> Draw_line { x1; y1; x2; y2 }) (expr inlining x1));
            (fun () -> found_map (fun y1 -> Draw_line { x1; y1; x2; y2 }) (expr inlining y1));
            (fun () -> found_map (fun x2 -> Draw_line { x1; y1; x2; y2 }) (expr inlining x2));
            (fun () -> found_map (fun y2 -> Draw_line { x1; y1; x2; y2 }) (expr inlining y2)) ]
    | Assign { local; value } -> found_map (fun value -> Assign { local; value }) (expr inlining value)
    | Assign_index { held; index; value } ->
        first_found
          [ (fun () -> found_map (fun index -> Assign_index { held; index; value }) (arithmetic inlining index));
            (fun () -> found_map (fun value -> Assign_index { held; index; value }) (expr inlining value)) ]
    | Assign_proved { proof; value } -> found_map (fun value -> Assign_proved { proof; value }) (expr inlining value)
    | Push { held; value } -> found_map (fun value -> Push { held; value }) (expr inlining value)
    | Expect { at; relation; actual; expected } ->
        first_found
          [ (fun () -> found_map (fun actual -> Expect { at; relation; actual; expected }) (arithmetic inlining actual));
            (fun () -> found_map (fun expected -> Expect { at; relation; actual; expected }) (arithmetic inlining expected)) ]
    | If { condition; chosen; otherwise } -> found_map (fun condition -> If { condition; chosen; otherwise }) (comparison inlining condition)
    | Run { func; arguments } -> (
        match List.assoc_opt (Func.index func) inlining.callees with
        | Some callee when arrays_held arguments -> Runs { callee; arguments }
        | Some _ | None -> found_map (fun arguments -> Run { func; arguments }) (argument_list inlining arguments))
    | Return _ -> .
    | Loop (While _) -> Blocked
    | Loop (Range { counter; limit; lo; hi; body; lengths; guard }) ->
        first_found
          [ (fun () -> found_map (fun lo -> Loop (Range { counter; limit; lo; hi; body; lengths; guard })) (arithmetic inlining lo));
            (fun () -> found_map (fun hi -> Loop (Range { counter; limit; lo; hi; body; lengths; guard })) (arithmetic inlining hi)) ]

  let statement inlining = function
    | Bind (Store { local; init }) -> found_map (fun init -> Bind (Store { local; init })) (expr inlining init)
    | Step s -> found_map (fun s -> Step s) (step inlining s)

  let walk = statement
end

type 'a rewritten = Unchanged | Rewritten of 'a

let kept original = function Unchanged -> original | Rewritten found -> found

let rec statements_hold_a_loop statements = List.exists statement_holds_a_loop statements

and statement_holds_a_loop = function Bind _ -> false | Step s -> step_holds_a_loop s

and step_holds_a_loop = function
  | Loop _ -> true
  | If { condition = _; chosen; otherwise } -> statements_hold_a_loop chosen || statements_hold_a_loop otherwise
  | Print _ | Draw_line _ | Assign _ | Assign_index _ | Assign_proved _ | Push _ | Expect _ | Run _ | Return _ -> false

let with_callee_if_inlinable calls inlining f =
  let index = function_index f in
  let callee =
    match f with
    | Valued { id = _; body = Valued_returns_at_end { statements; gives } } -> Some { statements; returned = Returns_value gives }
    | Void { id = _; body = Void_returns_at_end statements } -> Some { statements; returned = Returns_nothing }
    | Valued { id = _; body = Valued_returns_anywhere _ } | Void { id = _; body = Void_returns_anywhere _ } -> None
  in
  match callee with
  | Some callee when (not (List.exists (calls_itself calls) (reached calls [ index ]))) && not (statements_hold_a_loop callee.statements) ->
      if
        Walk_block_to_count_the_operations_it_does.walk (callee_body (List.length (function_parameters f)) callee) <= most_operations_inlined
      then { callees = (index, callee) :: inlining.callees }
      else inlining
  | Some _ | None -> inlining

module Walk_program_to_inline_each_call_the_rules_allow = struct

  let rec looped inlining next body =
    let statements, next = block inlining next (List.map statement_of body) in
    ((match statements with Unchanged -> Unchanged | Rewritten statements -> Rewritten (List.map looped_of statements)), next)

  and statement inlining next found =
    match Walk_statement_to_find_the_call_it_does_first.walk inlining found with
    | Runs { callee; arguments } ->
        let frame = callers_frame next arguments in
        let inlined, next = body_inlined inlining frame arguments (callee_body (List.length arguments) callee) in
        (Rewritten inlined, next)
    | Calls { statements; gives; arguments; scalar; rebuilt } ->
        let frame = callers_frame next arguments in
        let callee = { statements; returned = Returns_value gives } in
        let inlined, next = body_inlined inlining frame arguments (callee_body (List.length arguments) callee) in
        let after = rebuilt (Read (Local.make (frame.slot (List.length arguments + binds statements)) scalar)) in
        let rest, next = statement inlining next after in
        (Rewritten (inlined @ kept [ after ] rest), next)
    | Clear | Blocked -> descended inlining next found

  and descended inlining next = function
    | Step (If { condition; chosen; otherwise }) -> (
        let chosen_now, next = block inlining next chosen in
        let otherwise_now, next = block inlining next otherwise in
        match (chosen_now, otherwise_now) with
        | Unchanged, Unchanged -> (Unchanged, next)
        | Rewritten _, (Unchanged | Rewritten _) | Unchanged, Rewritten _ ->
            (Rewritten [ Step (If { condition; chosen = kept chosen chosen_now; otherwise = kept otherwise otherwise_now }) ], next))
    | Step (Loop (While { condition; body })) -> (
        match looped inlining next body with
        | Unchanged, next -> (Unchanged, next)
        | Rewritten body, next -> (Rewritten [ Step (Loop (While { condition; body })) ], next))
    | Step (Loop (Range { counter; limit; lo; hi; body; lengths = _; guard = _ })) -> (
        match looped inlining next body with
        | Unchanged, next -> (Unchanged, next)
        | Rewritten body, next -> (Rewritten [ Step (Loop (range_with_lengths_and_guard never ~counter ~limit ~lo ~hi (proof_of counter lo hi) body)) ], next))
    | Bind _ | Step (Print _ | Draw_line _ | Assign _ | Assign_index _ | Assign_proved _ | Push _ | Expect _ | Run _ | Return _) -> (Unchanged, next)

  and block inlining next statements =
    let results, next =
      List.fold_left
        (fun (results, next) found ->
          let result, next = statement inlining next found in
          (results @ [ (found, result) ], next))
        ([], next) statements
    in
    if List.for_all (function _, Unchanged -> true | _, Rewritten _ -> false) results then (Unchanged, next)
    else (Rewritten (List.concat_map (fun (found, result) -> kept [ found ] result) results), next)

  and body_inlined inlining frame arguments body =
    let renamed =
      Walk_callee_body_to_renumber_its_locals_into_the_callers_frame_and_swap_its_array_parameters_for_the_arguments.walk
        { slot = frame.slot; arguments } body
    in
    let bound =
      List.filter_map
        (function
          | Scalar_argument { parameter; value } -> Some (Bind (Store { local = Local.make (frame.slot (local_slot parameter)) (Local.scalar parameter); init = value }))
          | Array_argument _ -> None)
        arguments
    in
    let inlined, next = block inlining (frame.first_free + binds body) bound in
    (kept bound inlined @ renamed, next)

  let func inlining f =
    match f with
    | Valued { id; body = Valued_returns_at_end { statements; gives } } -> (
        let given = Local.make (function_locals f) (expr_scalar gives) in
        match block inlining (function_locals f + 1) (statements @ [ Bind (Store { local = given; init = gives }) ]) with
        | Unchanged, _ -> f
        | Rewritten statements, _ -> Valued { id; body = Valued_returns_at_end { statements; gives = Arithmetic (Operand (Read given)) } })
    | Void { id; body = Void_returns_at_end statements } -> (
        match block inlining (function_locals f) statements with
        | Unchanged, _ -> f
        | Rewritten statements, _ -> Void { id; body = Void_returns_at_end statements })
    | Valued { id = _; body = Valued_returns_anywhere _ } | Void { id = _; body = Void_returns_anywhere _ } -> f

  let top inlining (tops, next) = function
    | Statement s ->
        let statements, next = statement inlining next s in
        (tops @ List.map (fun s -> Statement s) (kept [ s ] statements), next)
    | (Set_global _ | Set_array_global _) as global -> (tops @ [ global ], next)

  let walk calls ({ functions; main } as program : checked) =
    let below = below_recursion calls in
    let inlining, functions =
      List.fold_left
        (fun (inlining, done_) f ->
          let f = if List.mem (function_index f) below then f else func inlining f in
          (with_callee_if_inlinable calls inlining f, done_ @ [ f ]))
        ({ callees = [] }, []) functions
    in
    let main, _ = List.fold_left (top inlining) ([], main_locals program) main in
    { functions; main }
end

module Walk_program_to_keep_only_the_functions_it_is_given_and_number_them_densely = struct
  let numbered numbering func = Func.numbered (List.assoc (Func.index func) numbering) func

  let rec operand : type k. (int * int) list -> k operand -> k operand =
   fun numbering o ->
    match o with
    | Constant _ | F64_constant _ | Read _ | Read_global _ | Index_proved _ | Length _ -> o
    | Call { func; arguments } -> Call { func = numbered numbering func; arguments = List.map (argument numbering) arguments }
    | Index { held; index } -> Index { held; index = arithmetic numbering index }
    | Sqrt argument -> Sqrt (expr numbering argument)
    | To_f64 argument -> To_f64 (expr numbering argument)
    | Widened { argument; wider } -> Widened { argument = expr numbering argument; wider }
    | Rounded_to_i64 { argument; rounding } -> Rounded_to_i64 { argument = expr numbering argument; rounding }
    | Negate negated -> Negate (arithmetic numbering negated)
    | Chosen { condition; chosen; otherwise } ->
        Chosen { condition = comparison numbering condition; chosen = expr numbering chosen; otherwise = expr numbering otherwise }

  and argument numbering = function
    | Scalar_argument { parameter; value } -> Scalar_argument { parameter; value = expr numbering value }
    | Array_argument { parameter; array } -> Array_argument { parameter; array = array_expr numbering array }

  and array_expr : type k. (int * int) list -> k array_expr -> k array_expr =
   fun numbering chosen ->
    match chosen with
    | Held _ -> chosen
    | Choose_held { condition; chosen; otherwise } ->
        Choose_held { condition = comparison numbering condition; chosen = array_expr numbering chosen; otherwise = array_expr numbering otherwise }

  and arithmetic : type k. (int * int) list -> k arithmetic -> k arithmetic =
   fun numbering -> function
    | Operand o -> Operand (operand numbering o)
    | Binary (operator, left, right) -> Binary (operator, arithmetic numbering left, arithmetic numbering right)

  and expr : type k. (int * int) list -> k expr -> k expr =
   fun numbering -> function
    | Arithmetic s -> Arithmetic (arithmetic numbering s)
    | Choose { condition; chosen; otherwise } ->
        Choose { condition = comparison numbering condition; chosen = expr numbering chosen; otherwise = expr numbering otherwise }

  and comparison numbering = function
    | Compare (relation, left, right) -> Compare (relation, arithmetic numbering left, arithmetic numbering right)

  let stored numbering = function Store { local; init } -> Store { local; init = expr numbering init }

  let rec step numbering returned = function
    | Print { ending; value } -> Print { ending; value = expr numbering value }
    | Draw_line { x1; y1; x2; y2 } ->
        Draw_line { x1 = expr numbering x1; y1 = expr numbering y1; x2 = expr numbering x2; y2 = expr numbering y2 }
    | Assign { local; value } -> Assign { local; value = expr numbering value }
    | Assign_index { held; index; value } -> Assign_index { held; index = arithmetic numbering index; value = expr numbering value }
    | Assign_proved { proof; value } -> Assign_proved { proof; value = expr numbering value }
    | Push { held; value } -> Push { held; value = expr numbering value }
    | Expect { at; relation; actual; expected } ->
        Expect { at; relation; actual = arithmetic numbering actual; expected = arithmetic numbering expected }
    | If { condition; chosen; otherwise } ->
        If
          {
            condition = comparison numbering condition;
            chosen = List.map (statement numbering returned) chosen;
            otherwise = List.map (statement numbering returned) otherwise;
          }
    | Run { func; arguments } -> Run { func = numbered numbering func; arguments = List.map (argument numbering) arguments }
    | Return r -> Return (returned r)
    | Loop (While { condition; body }) ->
        Loop (While { condition = comparison numbering condition; body = List.map (looped numbering returned) body })
    | Loop (Range { counter; limit; lo; hi; body; lengths; guard }) ->
        Loop
          (Range
             {
               counter;
               limit;
               lo = arithmetic numbering lo;
               hi = arithmetic numbering hi;
               body = List.map (looped numbering returned) body;
               lengths;
               guard;
             })

  and looped numbering returned = function
    | Bind_each store -> Bind_each (stored numbering store)
    | Each s -> Each (step numbering returned s)

  and statement numbering returned = function
    | Bind store -> Bind (stored numbering store)
    | Step s -> Step (step numbering returned s)

  let top numbering = function
    | Set_global { global; init } -> Set_global { global; init = expr numbering init }
    | Set_array_global { global; elements } -> Set_array_global { global; elements = List.map (expr numbering) elements }
    | Statement s -> Statement (statement numbering Fun.id s)

  let walk kept ({ functions; main } : checked) =
    let numbering = List.mapi (fun index old -> (old, index)) kept in
    {
      functions =
        List.filter_map
          (fun f ->
            if not (List.mem (function_index f) kept) then None
            else
              Some
                (match f with
                | Valued { id; body = Valued_returns_anywhere statements } ->
                    Valued { id = numbered numbering id; body = Valued_returns_anywhere (List.map (statement numbering (expr numbering)) statements) }
                | Valued { id; body = Valued_returns_at_end { statements; gives } } ->
                    Valued
                      {
                        id = numbered numbering id;
                        body = Valued_returns_at_end { statements = List.map (statement numbering Fun.id) statements; gives = expr numbering gives };
                      }
                | Void { id; body = Void_returns_anywhere statements } ->
                    Void { id = numbered numbering id; body = Void_returns_anywhere (List.map (statement numbering Fun.id) statements) }
                | Void { id; body = Void_returns_at_end statements } ->
                    Void { id = numbered numbering id; body = Void_returns_at_end (List.map (statement numbering Fun.id) statements) }))
          functions;
      main = List.map (top numbering) main;
    }
end

module Walk_program_to_read_each_global_bound_to_a_literal_as_that_literal = struct
  type literal = Literal : 'k Global.t * 'k operand -> literal

  let read_as_literal : type k. literal list -> k Global.t -> k operand -> k operand =
   fun literals global o ->
    match List.find_opt (fun (Literal (bound, _)) -> Global.index bound = Global.index global) literals with
    | Some (Literal (bound, literal)) -> ( match same_scalar (Global.scalar bound) (Global.scalar global) with Some Same -> literal | None -> o)
    | None -> o

  let rec operand : type k. literal list -> k operand -> k operand =
   fun literals o ->
    match o with
    | Constant _ | F64_constant _ | Read _ | Index_proved _ | Length _ -> o
    | Read_global global -> read_as_literal literals global o
    | Call { func; arguments } -> Call { func; arguments = List.map (argument literals) arguments }
    | Index { held; index } -> Index { held; index = arithmetic literals index }
    | Sqrt e -> Sqrt (expr literals e)
    | To_f64 e -> To_f64 (expr literals e)
    | Widened { argument; wider } -> Widened { argument = expr literals argument; wider }
    | Rounded_to_i64 { argument; rounding } -> Rounded_to_i64 { argument = expr literals argument; rounding }
    | Negate negated -> Negate (arithmetic literals negated)
    | Chosen { condition; chosen; otherwise } ->
        Chosen { condition = comparison literals condition; chosen = expr literals chosen; otherwise = expr literals otherwise }

  and argument literals = function
    | Scalar_argument { parameter; value } -> Scalar_argument { parameter; value = expr literals value }
    | Array_argument { parameter; array } -> Array_argument { parameter; array = array_expr literals array }

  and array_expr : type k. literal list -> k array_expr -> k array_expr =
   fun literals -> function
    | Held _ as held -> held
    | Choose_held { condition; chosen; otherwise } ->
        Choose_held { condition = comparison literals condition; chosen = array_expr literals chosen; otherwise = array_expr literals otherwise }

  and arithmetic : type k. literal list -> k arithmetic -> k arithmetic =
   fun literals -> function
    | Operand o -> Operand (operand literals o)
    | Binary (operator, left, right) -> Binary (operator, arithmetic literals left, arithmetic literals right)

  and expr : type k. literal list -> k expr -> k expr =
   fun literals -> function
    | Arithmetic a -> Arithmetic (arithmetic literals a)
    | Choose { condition; chosen; otherwise } ->
        Choose { condition = comparison literals condition; chosen = expr literals chosen; otherwise = expr literals otherwise }

  and comparison literals = function Compare (relation, left, right) -> Compare (relation, arithmetic literals left, arithmetic literals right)

  let stored literals = function Store { local; init } -> Store { local; init = expr literals init }

  let rec step : type r. literal list -> (r -> r) -> r step -> r step =
   fun literals returned -> function
    | Print { ending; value } -> Print { ending; value = expr literals value }
    | Draw_line { x1; y1; x2; y2 } -> Draw_line { x1 = expr literals x1; y1 = expr literals y1; x2 = expr literals x2; y2 = expr literals y2 }
    | Assign { local; value } -> Assign { local; value = expr literals value }
    | Assign_index { held; index; value } -> Assign_index { held; index = arithmetic literals index; value = expr literals value }
    | Assign_proved { proof; value } -> Assign_proved { proof; value = expr literals value }
    | Push { held; value } -> Push { held; value = expr literals value }
    | Expect { at; relation; actual; expected } -> Expect { at; relation; actual = arithmetic literals actual; expected = arithmetic literals expected }
    | If { condition; chosen; otherwise } ->
        If
          {
            condition = comparison literals condition;
            chosen = List.map (statement literals returned) chosen;
            otherwise = List.map (statement literals returned) otherwise;
          }
    | Run { func; arguments } -> Run { func; arguments = List.map (argument literals) arguments }
    | Return r -> Return (returned r)
    | Loop (While { condition; body }) -> Loop (While { condition = comparison literals condition; body = List.map (looped literals returned) body })
    | Loop (Range { counter; limit; lo; hi; body; lengths; guard }) ->
        Loop (Range { counter; limit; lo = arithmetic literals lo; hi = arithmetic literals hi; body = List.map (looped literals returned) body; lengths; guard })

  and looped : type r. literal list -> (r -> r) -> r looped -> r looped =
   fun literals returned -> function Bind_each store -> Bind_each (stored literals store) | Each s -> Each (step literals returned s)

  and statement : type r. literal list -> (r -> r) -> r statement -> r statement =
   fun literals returned -> function Bind store -> Bind (stored literals store) | Step s -> Step (step literals returned s)

  let top literals = function
    | Set_global { global; init } -> Set_global { global; init = expr literals init }
    | Set_array_global { global; elements } -> Set_array_global { global; elements = List.map (expr literals) elements }
    | Statement s -> Statement (statement literals never s)

  let func literals = function
    | Valued { id; body = Valued_returns_anywhere statements } ->
        Valued { id; body = Valued_returns_anywhere (List.map (statement literals (expr literals)) statements) }
    | Valued { id; body = Valued_returns_at_end { statements; gives } } ->
        Valued { id; body = Valued_returns_at_end { statements = List.map (statement literals never) statements; gives = expr literals gives } }
    | Void { id; body = Void_returns_anywhere statements } -> Void { id; body = Void_returns_anywhere (List.map (statement literals Fun.id) statements) }
    | Void { id; body = Void_returns_at_end statements } -> Void { id; body = Void_returns_at_end (List.map (statement literals never) statements) }

  let bound_in_order (literals, tops) found =
    let found = top literals found in
    match found with
    | Set_global { global; init } -> (
        match as_literal init with Some literal -> (Literal (global, literal) :: literals, tops @ [ found ]) | None -> (literals, tops @ [ found ]))
    | Set_array_global _ | Statement _ -> (literals, tops @ [ found ])

  let walk ({ functions; main } : checked) =
    let literals, main = List.fold_left bound_in_order ([], []) main in
    { functions = List.map (func literals) functions; main }
end

module Inlined : sig
  type t

  val make : checked -> t
  val program : t -> checked
end = struct
  type t = checked

  let make program = program
  let program inlined = inlined
end

let inlined checked =
  let program = Walk_program_to_inline_each_call_the_rules_allow.walk (Walk_program_to_list_the_functions_called_by_main_and_by_each_function.walk checked) checked in
  let calls = Walk_program_to_list_the_functions_called_by_main_and_by_each_function.walk program in
  let kept = List.sort compare (reached calls calls.from_main) in
  let program =
    if List.length kept = List.length program.functions then program
    else Walk_program_to_keep_only_the_functions_it_is_given_and_number_them_densely.walk kept program
  in
  Inlined.make (Walk_program_to_read_each_global_bound_to_a_literal_as_that_literal.walk program)
