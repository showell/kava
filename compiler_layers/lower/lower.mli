open Vocabulary

module Value : sig
  type !'k t

  val index : 'k t -> int
  val scalar : 'k t -> 'k scalar
end

module Header : sig
  type !'k t

  val index : 'k t -> int
  val scalar : 'k t -> 'k scalar
end

module Elements : sig
  type !'k t

  val index : 'k t -> int
  val scalar : 'k t -> 'k scalar
end

module Bounded : sig
  type t

  val index : t -> int
end

module Var : sig
  type !'k t

  val index : 'k t -> int
  val scalar : 'k t -> 'k scalar
end

module Global : sig
  type !'k t

  val index : 'k t -> int
end

module Array_global : sig
  type !'k t

  val index : 'k t -> int
  val scalar : 'k t -> 'k scalar
end

module Func : sig
  type !'gives t

  val index : 'gives t -> int
end

module Small : sig
  type t

  val int : t -> int
end

type comparison = Compare : relation * 'k Value.t * 'k Value.t -> comparison

type _ operation =
  | Constant : value -> integer_valued Value.t operation
  | F64_constant : F64.t -> f64_valued Value.t operation
  | Get : 'k Var.t -> 'k Value.t operation
  | Read_global : 'k Global.t -> 'k Value.t operation
  | Arithmetic : { operator : 'k operator; left : 'k Value.t; right : 'k Value.t } -> 'k Value.t operation
  | Negate : 'k Value.t -> 'k Value.t operation
  | Call : { func : 'k scalar Func.t; arguments : argument list } -> 'k Value.t operation
  | Sqrt : f64_valued Value.t -> f64_valued Value.t operation
  | To_f64 : integer_valued Value.t -> f64_valued Value.t operation
  | Widened : { argument : integer_valued Value.t; wider : integer } -> integer_valued Value.t operation
  | Rounded_to_i64 : { argument : f64_valued Value.t; rounding : rounding } -> integer_valued Value.t operation
  | Choose : { condition : condition; chosen : 'k Value.t giving; otherwise : 'k Value.t giving } -> 'k Value.t operation
  | Global_header : 'k Array_global.t -> 'k Header.t operation
  | Choose_header : { condition : condition; chosen : 'k Header.t giving; otherwise : 'k Header.t giving } -> 'k Header.t operation
  | Length : 'k Header.t -> integer_valued Value.t operation
  | Elements_pointer : 'k Header.t -> 'k Elements.t operation
  | Fixed_elements : 'k Array_global.t -> 'k Elements.t operation
  | Bounds_checked : { index : integer_valued Value.t; header : 'k Header.t } -> Bounded.t operation
  | Known_in_bounds : integer_valued Value.t -> Bounded.t operation
  | Element_at : { elements : 'k Elements.t; at : Bounded.t } -> 'k Value.t operation
  | Offset : { index : Bounded.t; by : Small.t } -> integer_valued Value.t operation

and 't giving = { computed : definition list; gives : 't }
and definition = Define : 't * 't operation -> definition
and argument = Scalar_argument : 'k Value.t -> argument | Array_argument : 'k Header.t -> argument
and condition = Compared of comparison | And of condition * condition giving | Or of condition * condition giving | Not of condition

type ('returns, 'jumps) statement =
  | Compute : definition -> ('returns, 'jumps) statement
  | Set : 'k Var.t * 'k Value.t -> ('returns, 'jumps) statement
  | Set_element : { elements : 'k Elements.t; at : Bounded.t; value : 'k Value.t } -> ('returns, 'jumps) statement
  | Push : { header : 'k Header.t; value : 'k Value.t } -> ('returns, 'jumps) statement
  | Print : { ending : ending; value : 'k Value.t } -> ('returns, 'jumps) statement
  | Draw_line : { x1 : f64_valued Value.t; y1 : f64_valued Value.t; x2 : f64_valued Value.t; y2 : f64_valued Value.t } -> ('returns, 'jumps) statement
  | Expect : { at : position; relation : relation; actual : 'k Value.t; expected : 'k Value.t } -> ('returns, 'jumps) statement
  | Run : { func : unit Func.t; arguments : argument list } -> ('returns, 'jumps) statement
  | If : { condition : condition; chosen : ('returns, 'jumps) statement list; otherwise : ('returns, 'jumps) statement list } -> ('returns, 'jumps) statement
  | While : { computed : definition list; condition : condition; body : ('returns, jump) statement list } -> ('returns, 'jumps) statement
  | Range : {
      counter : integer_valued Value.t;
      lo : integer_valued Value.t;
      hi : integer_valued Value.t;
      proved : Bounded.t list;
      body : ('returns, jump) statement list;
    }
      -> ('returns, 'jumps) statement
  | Return : 'returns -> ('returns, 'jumps) statement
  | Loop_jump : 'jumps -> ('returns, 'jumps) statement

type parameter = Scalar_parameter : 'k Value.t -> parameter | Array_parameter : 'k Header.t -> parameter

type 'k valued_body = { earlier : ('k Value.t, nothing) statement list; last : 'k valued_end }
and 'k valued_end = Ends_with_return of 'k Value.t | Ends_with_if of { condition : condition; chosen : 'k valued_body; otherwise : 'k valued_body }

type func =
  | Valued : { id : 'k scalar Func.t; parameters : parameter list; body : 'k valued_body } -> func
  | Void : { id : unit Func.t; parameters : parameter list; body : (unit, nothing) statement list } -> func

type top =
  | Set_global : { global : 'k Global.t; value : 'k Value.t } -> top
  | Set_array_global : { global : 'k Array_global.t; elements : 'k Value.t list } -> top
  | Main_statement : (nothing, nothing) statement -> top

type program = { functions : func list; main : top list; globals : int }

val constant_given : 'k Value.t giving -> Int64.t option

type hoisting = Per_range | Function_wide

val program : hoisting:hoisting -> Check.Inlined.t -> program
val constructors_held : program -> string list
