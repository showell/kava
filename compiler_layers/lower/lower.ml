open Vocabulary

module Value : sig
  type !'k t

  val make : int -> 'k scalar -> 'k t
  val index : 'k t -> int
  val scalar : 'k t -> 'k scalar
end = struct
  type 'k t = { index : int; scalar : 'k scalar }

  let make index scalar = { index; scalar }
  let index { index; scalar = _ } = index
  let scalar { index = _; scalar } = scalar
end

module Header : sig
  type !'k t

  val make : int -> 'k scalar -> 'k t
  val index : 'k t -> int
  val scalar : 'k t -> 'k scalar
end = struct
  type 'k t = { index : int; scalar : 'k scalar }

  let make index scalar = { index; scalar }
  let index { index; scalar = _ } = index
  let scalar { index = _; scalar } = scalar
end

module Elements : sig
  type !'k t

  val make : int -> 'k scalar -> 'k t
  val index : 'k t -> int
  val scalar : 'k t -> 'k scalar
end = struct
  type 'k t = { index : int; scalar : 'k scalar }

  let make index scalar = { index; scalar }
  let index { index; scalar = _ } = index
  let scalar { index = _; scalar } = scalar
end

module Var : sig
  type !'k t

  val make : int -> 'k scalar -> 'k t
  val index : 'k t -> int
  val scalar : 'k t -> 'k scalar
end = struct
  type 'k t = { index : int; scalar : 'k scalar }

  let make index scalar = { index; scalar }
  let index { index; scalar = _ } = index
  let scalar { index = _; scalar } = scalar
end

module Global : sig
  type !'k t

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
  type !'k t

  val make : int -> 'k scalar -> 'k t
  val index : 'k t -> int
  val scalar : 'k t -> 'k scalar
end = struct
  type 'k t = { index : int; scalar : 'k scalar }

  let make index scalar = { index; scalar }
  let index { index; scalar = _ } = index
  let scalar { index = _; scalar } = scalar
end


module Bounded : sig
  type t

  val make : int -> t
  val index : t -> int
end = struct
  type t = int

  let make index = index
  let index bounded = bounded
end

module Func : sig
  type !'gives t

  val make : int -> 'gives -> 'gives t
  val index : 'gives t -> int
  val gives : 'gives t -> 'gives
end = struct
  type 'gives t = { index : int; gives : 'gives }

  let make index gives = { index; gives }
  let index { index; gives = _ } = index
  let gives { index = _; gives } = gives
end

module Small : sig
  type t

  val of_value : value -> t option
  val integer : t -> integer
  val int : t -> int
end = struct
  type t = { integer : integer; bits : int }

  let of_value value =
    let bits = value_bits value in
    match value_integer value with
    | I64 | U64 ->
        if Int64.compare bits 0L >= 0 && Int64.compare bits 0x7fffffffL <= 0 then Some { integer = value_integer value; bits = Int64.to_int bits } else None
    | U8 | U32 | I32 -> None

  let integer { integer; bits = _ } = integer
  let int { integer = _; bits } = bits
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
type hoisting = Per_range | Function_wide

module Slots = Map.Make (Int)

type numbering = { mutable temporaries : int; mutable variables : int; mutable known : value Slots.t }

let fresh numbering =
  let index = numbering.temporaries in
  numbering.temporaries <- index + 1;
  index

let fresh_variable numbering =
  let index = numbering.variables in
  numbering.variables <- index + 1;
  index

let define : type t. numbering -> t operation -> t =
 fun numbering operation ->
  let index = fresh numbering in
  match operation with
  | Constant value ->
      numbering.known <- Slots.add index value numbering.known;
      Value.make index (Integer_scalar (value_integer value))
  | F64_constant _ -> Value.make index F64_scalar
  | Get var -> Value.make index (Var.scalar var)
  | Read_global global -> Value.make index (Global.scalar global)
  | Arithmetic { operator = _; left; right = _ } -> Value.make index (Value.scalar left)
  | Negate negated -> Value.make index (Value.scalar negated)
  | Call { func; arguments = _ } -> Value.make index (Func.gives func)
  | Sqrt _ -> Value.make index F64_scalar
  | To_f64 _ -> Value.make index F64_scalar
  | Widened { argument = _; wider } -> Value.make index (Integer_scalar wider)
  | Rounded_to_i64 _ -> Value.make index i64_scalar
  | Choose { condition = _; chosen; otherwise = _ } -> Value.make index (Value.scalar chosen.gives)
  | Global_header global -> Header.make index (Array_global.scalar global)
  | Choose_header { condition = _; chosen; otherwise = _ } -> Header.make index (Header.scalar chosen.gives)
  | Length _ -> Value.make index i64_scalar
  | Elements_pointer header -> Elements.make index (Header.scalar header)
  | Fixed_elements global -> Elements.make index (Array_global.scalar global)
  | Bounds_checked _ -> Bounded.make index
  | Known_in_bounds _ -> Bounded.make index
  | Element_at { elements; at = _ } -> Value.make index (Elements.scalar elements)
  | Offset { index = _; by } -> Value.make index (Integer_scalar (Small.integer by))

let constant_given : type k. k Value.t giving -> Int64.t option =
 fun { computed; gives } ->
  match computed with
  | [ Define (defined, operation) ] -> (
      match operation with
      | Constant value -> if Value.index defined = Value.index gives then Some (value_bits value) else None
      | F64_constant f -> if Value.index defined = Value.index gives then Some (F64.bits f) else None
      | Get _ | Read_global _ | Arithmetic _ | Negate _ | Call _ | Sqrt _ | To_f64 _ | Widened _ | Rounded_to_i64 _ | Choose _ | Global_header _ | Choose_header _
      | Length _ | Elements_pointer _ | Fixed_elements _ | Bounds_checked _ | Known_in_bounds _ | Element_at _ | Offset _ ->
          None)
  | [] | _ :: _ :: _ -> None

module Bound_to (Key : sig
  type 'k t

  val slot : 'k t -> int
  val same : 'a t -> 'b t -> ('a, 'b) same option
end) (Bound : sig
  type 'k t
end) : sig
  type t

  val empty : t
  val add : 'k Key.t -> 'k Bound.t -> t -> t
  val find : 'k Key.t -> t -> 'k Bound.t option
end = struct
  type binding = Binding : 'k Key.t * 'k Bound.t -> binding
  type t = binding Slots.t

  let empty = Slots.empty
  let add key bound map = Slots.add (Key.slot key) (Binding (key, bound)) map

  let find : type k. k Key.t -> t -> k Bound.t option =
   fun key map ->
    match Slots.find_opt (Key.slot key) map with
    | Some (Binding (found, bound)) -> ( match Key.same found key with Some Same -> Some bound | None -> None)
    | None -> None
end

module Consts =
  Bound_to
    (struct
      type 'k t = 'k Check.Local.t

      let slot local = Check.Frame_slot.index (Check.Local.frame_slot local)
      let same = Check.Local.same
    end)
    (Value)

module Lets =
  Bound_to
    (struct
      type 'k t = 'k Check.Let_local.t

      let slot local = Check.Frame_slot.index (Check.Local.frame_slot (Check.Let_local.local local))
      let same a b = Check.Local.same (Check.Let_local.local a) (Check.Let_local.local b)
    end)
    (Var)

module Array_parameters =
  Bound_to
    (struct
      type 'k t = 'k Check.Array_local.t

      let slot local = Check.Frame_slot.index (Check.Array_local.frame_slot local)
      let same = Check.Array_local.same
    end)
    (Header)
type hoisted = Hoisted : 'k Check.held * 'k Elements.t -> hoisted
type proved_pair = Proved_pair : 'k Check.held * Bounded.t -> proved_pair
type proving = { counter : integer_valued Check.Local.t; mutable pairs : proved_pair list }

type operand_key = Temporary of int | Known_value of value

module Operands = Map.Make (struct
  type t = operand_key

  let compare = compare
end)

module Arrays = Map.Make (struct
  type t = Check.array_identity

  let compare = compare
end)

module Computed = Map.Make (struct
  type t = integer_valued operator * operand_key * operand_key

  let compare = compare
end)

type established = { mutable checks : Bounded.t Arrays.t Operands.t; mutable values : integer_valued Value.t Computed.t }

type env = {
  inlined : Check.Inlined.t;
  numbering : numbering;
  consts : Consts.t;
  lets : Lets.t;
  arrays : Array_parameters.t;
  hoisted : hoisted list;
  ranges : proving list;
  established : established;
  fixed : int Slots.t;
}

type defs = definition list ref

let emit : type t. env -> defs -> t operation -> t =
 fun env defs operation ->
  let defined = define env.numbering operation in
  defs := Define (defined, operation) :: !defs;
  defined

let known env value = Slots.find_opt (Value.index value) env.numbering.known

let within_fixed : type k. env -> k Check.held -> integer_valued Value.t -> bool =
 fun env held index ->
  match held with
  | Check.Local_held _ -> false
  | Check.Global_held global -> (
      match (known env index, Slots.find_opt (Check.Array_global.index global) env.fixed) with
      | Some value, Some length -> Int64.unsigned_compare (value_bits value) (Int64.of_int length) < 0
      | None, _ | Some _, None -> false)

let nested env = { env with established = { checks = env.established.checks; values = env.established.values } }

let operand_key env value = match known env value with Some found -> Known_value found | None -> Temporary (Value.index value)

let bounds_checked env defs held index found =
  if within_fixed env held index then emit env defs (Known_in_bounds index)
  else
    let operand = operand_key env index in
    let array = Check.identity held in
    let arrays = Option.value (Operands.find_opt operand env.established.checks) ~default:Arrays.empty in
    match Arrays.find_opt array arrays with
    | Some at -> at
    | None ->
        let at = emit env defs (Bounds_checked { index; header = Lazy.force found }) in
        env.established.checks <- Operands.add operand (Arrays.add array at arrays) env.established.checks;
        at

let reused : type k. env -> k operator -> k Value.t -> operand_key -> (unit -> k Value.t) -> k Value.t =
 fun env operator left right made ->
  match Value.scalar left with
  | F64_scalar -> made ()
  | Integer_scalar _ -> (
      let key = (operator, operand_key env left, right) in
      match Computed.find_opt key env.established.values with
      | Some value -> value
      | None ->
          let value = made () in
          env.established.values <- Computed.add key value env.established.values;
          value)

let computes defs = List.rev_map (fun d -> Compute d) !defs
let global_of global = Global.make (Check.Global.index global) (Check.Global.scalar global)
let array_global_of global = Array_global.make (Check.Array_global.index global) (Check.held_scalar (Check.Global_held global))
let func_of env func = Func.make (Check.Inlined.number env.inlined func) (Check.Func.gives func)

let read : type k. env -> defs -> k Check.Local.t -> k Value.t =
 fun env defs local ->
  match Check.Let_local.of_local local with
  | Some let_local -> ( match Lets.find let_local env.lets with Some var -> emit env defs (Get var) | None -> invalid_arg "Lower: a let read before it is bound")
  | None -> ( match Consts.find local env.consts with Some value -> value | None -> invalid_arg "Lower: a const read before it is bound")

let header : type k. env -> defs -> k Check.held -> k Header.t =
 fun env defs held ->
  match held with
  | Check.Local_held local -> (
      match Array_parameters.find local env.arrays with Some found -> found | None -> invalid_arg "Lower: an array read before it is bound")
  | Check.Global_held global -> emit env defs (Global_header (array_global_of global))

let hoisted_elements : type k. env -> k Check.held -> k Elements.t option =
 fun env held ->
  List.find_map
    (fun (Hoisted (found, elements)) : k Elements.t option -> match Check.same_held found held with Some Same -> Some elements | None -> None)
    env.hoisted

let elements_behind : type k. env -> defs -> k Check.held -> k Header.t Lazy.t -> k Elements.t =
 fun env defs held found ->
  match hoisted_elements env held with
  | Some elements -> elements
  | None -> (
      match held with
      | Check.Global_held global when Slots.mem (Check.Array_global.index global) env.fixed -> emit env defs (Fixed_elements (array_global_of global))
      | Check.Global_held _ | Check.Local_held _ -> emit env defs (Elements_pointer (Lazy.force found)))

let elements_of env defs held = elements_behind env defs held (lazy (header env defs held))

let checked_element : type k. env -> defs -> k Check.held -> integer_valued Value.t -> k Elements.t * Bounded.t =
 fun env defs held index ->
  let found = lazy (header env defs held) in
  let at = bounds_checked env defs held index found in
  (elements_behind env defs held found, at)

let proved_at env proof =
  let held = Check.Proof.held proof in
  let counter = Check.Proof.counter proof in
  match List.find_opt (fun proving -> Option.is_some (Check.Local.same proving.counter counter)) env.ranges with
  | None -> invalid_arg "Lower: a proof outside its range"
  | Some proving -> (
      match List.find_map (fun (Proved_pair (found, at)) -> if Check.same_array (Check.Some_held found) (Check.Some_held held) then Some at else None) proving.pairs with
      | Some at -> at
      | None ->
          let at = Bounded.make (fresh env.numbering) in
          proving.pairs <- Proved_pair (held, at) :: proving.pairs;
          at)

let giving env lowered =
  let defs = ref [] in
  let gives = lowered (nested env) defs in
  { computed = List.rev !defs; gives }

type _ right_operand = Constant_right : value -> integer_valued right_operand | Not_constant_right : 'k right_operand

let right_operand : type k. k Check.arithmetic -> k right_operand = function
  | Check.Operand (Check.Constant value) -> Constant_right value
  | Check.Operand
      ( Check.F64_constant _ | Check.Read _ | Check.Read_global _ | Check.Call _ | Check.Index _ | Check.Index_proved _ | Check.Length _ | Check.Sqrt _
      | Check.To_f64 _ | Check.Widened _ | Check.Rounded_to_i64 _ | Check.Negate _ | Check.Chosen _ )
  | Check.Binary _ ->
      Not_constant_right

let passed env left by =
  match (Value.scalar left, known env left) with
  | Integer_scalar _, Some _ -> None
  | Integer_scalar integer, None ->
      if integer <> Small.integer by then None
      else Option.bind (Operands.find_opt (Temporary (Value.index left)) env.established.checks) (fun arrays -> Option.map snd (Arrays.choose_opt arrays))

let offset env operator left value =
  match operator with
  | Subtract | Multiply | Divide | Remainder -> None
  | Add -> Option.bind (Small.of_value value) (fun by -> Option.map (fun index -> Offset { index; by }) (passed env left by))

let i64_folded : integer_valued operator -> Int64.t -> Int64.t -> Int64.t option =
 fun operator a b ->
  let non_negative x = Int64.compare x 0L >= 0 in
  let signs_differ x y = non_negative x <> non_negative y in
  match operator with
  | Add ->
      let sum = Int64.add a b in
      if (not (signs_differ a b)) && signs_differ sum a then None else Some sum
  | Subtract ->
      let difference = Int64.sub a b in
      if signs_differ a b && signs_differ difference a then None else Some difference
  | Multiply ->
      if Int64.equal a 0L || Int64.equal b 0L then Some 0L
      else
        let product = Int64.mul a b in
        if (Int64.equal b (-1L) && Int64.equal a Int64.min_int) || not (Int64.equal (Int64.div product b) a)
        then None
        else Some product
  | Divide | Remainder -> None

let folded : type k. env -> defs -> k operator -> k Value.t -> k Value.t -> k Value.t option =
 fun env defs operator left right ->
  match (Value.scalar left, known env left, known env right) with
  | Integer_scalar I64, Some a, Some b -> (
      match i64_folded operator (value_bits a) (value_bits b) with Some bits -> Some (emit env defs (Constant (I64_value bits))) | None -> None)
  | Integer_scalar (U8 | U32 | I32 | U64 | I64), _, _ | F64_scalar, _, _ -> None

let rec operand : type k. env -> defs -> k Check.operand -> k Value.t =
 fun env defs found ->
  match found with
  | Check.Constant value -> emit env defs (Constant value)
  | Check.F64_constant f -> emit env defs (F64_constant f)
  | Check.Read local -> read env defs local
  | Check.Read_global global -> emit env defs (Read_global (global_of global))
  | Check.Call { func; arguments } ->
      let arguments = List.map (argument env defs) arguments in
      emit env defs (Call { func = func_of env func; arguments })
  | Check.Index { held; index } ->
      let elements, at = checked_element env defs held (arithmetic env defs index) in
      emit env defs (Element_at { elements; at })
  | Check.Index_proved proof ->
      let at = proved_at env proof in
      let elements = elements_of env defs (Check.Proof.held proof) in
      emit env defs (Element_at { elements; at })
  | Check.Length held -> emit env defs (Length (header env defs held))
  | Check.Sqrt argument -> emit env defs (Sqrt (expr env defs argument))
  | Check.To_f64 argument -> emit env defs (To_f64 (expr env defs argument))
  | Check.Widened { argument; wider } -> emit env defs (Widened { argument = expr env defs argument; wider })
  | Check.Rounded_to_i64 { argument; rounding } -> emit env defs (Rounded_to_i64 { argument = expr env defs argument; rounding })
  | Check.Negate negated -> emit env defs (Negate (arithmetic env defs negated))
  | Check.Chosen { condition; chosen; otherwise } -> choose env defs condition chosen otherwise

and choose : type k. env -> defs -> Check.condition -> k Check.expr -> k Check.expr -> k Value.t =
 fun env defs tested chosen otherwise ->
  let condition = condition env defs tested in
  let chosen = giving env (fun env defs -> expr env defs chosen) in
  let otherwise = giving env (fun env defs -> expr env defs otherwise) in
  emit env defs (Choose { condition; chosen; otherwise })

and arithmetic : type k. env -> defs -> k Check.arithmetic -> k Value.t =
 fun env defs found ->
  match found with
  | Check.Operand o -> operand env defs o
  | Check.Binary (operator, left, right) -> (
      let left = arithmetic env defs left in
      let finish right = match folded env defs operator left right with Some value -> value | None -> emit env defs (Arithmetic { operator; left; right }) in
      match right_operand right with
      | Constant_right value ->
          reused env operator left (Known_value value) (fun () ->
              match offset env operator left value with Some offset -> emit env defs offset | None -> finish (arithmetic env defs right))
      | Not_constant_right ->
          let right = arithmetic env defs right in
          reused env operator left (operand_key env right) (fun () -> finish right))

and expr : type k. env -> defs -> k Check.expr -> k Value.t =
 fun env defs found ->
  match found with
  | Check.Arithmetic a -> arithmetic env defs a
  | Check.Choose { condition; chosen; otherwise } -> choose env defs condition chosen otherwise

and comparison env defs (Check.Compare (relation, left, right)) =
  let left = arithmetic env defs left in
  let right = arithmetic env defs right in
  Compare (relation, left, right)

and condition env defs = function
  | Check.Compared compared -> Compared (comparison env defs compared)
  | Check.And (left, right) ->
      let left = condition env defs left in
      And (left, giving env (fun env defs -> condition env defs right))
  | Check.Or (left, right) ->
      let left = condition env defs left in
      Or (left, giving env (fun env defs -> condition env defs right))
  | Check.Not negated -> Not (condition env defs negated)

and argument env defs = function
  | Check.Scalar_argument { parameter = _; value } -> Scalar_argument (expr env defs value)
  | Check.Array_argument { parameter = _; array } -> Array_argument (array_expr env defs array)

and array_expr : type k. env -> defs -> k Check.array_expr -> k Header.t =
 fun env defs found ->
  match found with
  | Check.Held held -> header env defs held
  | Check.Choose_held { condition = tested; chosen; otherwise } ->
      let condition = condition env defs tested in
      let chosen = giving env (fun env defs -> array_expr env defs chosen) in
      let otherwise = giving env (fun env defs -> array_expr env defs otherwise) in
      emit env defs (Choose_header { condition; chosen; otherwise })

let lowered lower =
  let defs = ref [] in
  let statements = lower defs in
  computes defs @ statements

let bind env (Check.Store { local; init }) =
  let defs = ref [] in
  let value = expr env defs init in
  match Check.Let_local.of_local local with
  | None -> (computes defs, { env with consts = Consts.add local value env.consts })
  | Some let_local ->
      let var = Var.make (fresh_variable env.numbering) (Check.Local.scalar local) in
      (computes defs @ [ Set (var, value) ], { env with lets = Lets.add let_local var env.lets })

let assignment : type k r j. env -> k Check.Let_local.t -> k Value.t -> (r, j) statement =
 fun env local value -> match Lets.find local env.lets with Some var -> Set (var, value) | None -> invalid_arg "Lower: an assignment before its let"

let rec block : type a r j. env -> (env -> defs -> a -> r) -> (a, j) Check.statement list -> (r, j) statement list * env =
 fun env returned statements ->
  match statements with
  | [] -> ([], env)
  | Check.Bind store :: rest ->
      let code, env = bind env store in
      let more, env = block env returned rest in
      (code @ more, env)
  | Check.Step s :: rest ->
      let code = step env returned s in
      let more, env = block env returned rest in
      (code @ more, env)

and looped_block : type a r j. env -> (env -> defs -> a -> r) -> (a, j) Check.looped list -> (r, j) statement list =
 fun env returned body ->
  match body with
  | [] -> []
  | Check.Bind_each store :: rest ->
      let code, env = bind env store in
      code @ looped_block env returned rest
  | Check.Each s :: rest ->
      let code = step env returned s in
      code @ looped_block env returned rest

and step : type a r j. env -> (env -> defs -> a -> r) -> (a, j) Check.step -> (r, j) statement list =
 fun env returned found ->
  match found with
  | Check.Print { ending; value } -> lowered (fun defs -> [ Print { ending; value = expr env defs value } ])
  | Check.Draw_line { x1; y1; x2; y2 } ->
      lowered (fun defs ->
          let x1 = expr env defs x1 in
          let y1 = expr env defs y1 in
          let x2 = expr env defs x2 in
          let y2 = expr env defs y2 in
          [ Draw_line { x1; y1; x2; y2 } ])
  | Check.Assign { local; value } -> lowered (fun defs -> [ assignment env local (expr env defs value) ])
  | Check.Assign_index { held; index; value } ->
      lowered (fun defs ->
          let index = arithmetic env defs index in
          let value = expr env defs value in
          let elements, at = checked_element env defs held index in
          [ Set_element { elements; at; value } ])
  | Check.Assign_proved { proof; value } ->
      lowered (fun defs ->
          let value = expr env defs value in
          let at = proved_at env proof in
          let elements = elements_of env defs (Check.Proof.held proof) in
          [ Set_element { elements; at; value } ])
  | Check.Push { held; value } ->
      lowered (fun defs ->
          let value = expr env defs value in
          let header = header env defs held in
          [ Push { header; value } ])
  | Check.Expect { at; relation; actual; expected } ->
      lowered (fun defs ->
          let actual = arithmetic env defs actual in
          let expected = arithmetic env defs expected in
          [ Expect { at; relation; actual; expected } ])
  | Check.If { condition = tested; chosen; otherwise } ->
      lowered (fun defs ->
          let condition = condition env defs tested in
          let chosen, _ = block (nested env) returned chosen in
          let otherwise, _ = block (nested env) returned otherwise in
          [ If { condition; chosen; otherwise } ])
  | Check.Run { func; arguments } ->
      lowered (fun defs ->
          let arguments = List.map (argument env defs) arguments in
          [ Run { func = func_of env func; arguments } ])
  | Check.Return r -> lowered (fun defs -> [ Return (returned env defs r) ])
  | Check.Loop_jump jump -> [ Loop_jump jump ]
  | Check.Loop (Check.While { condition = tested; body }) ->
      let env = nested env in
      let defs = ref [] in
      let condition = condition env defs tested in
      let computed = List.rev !defs in
      [ While { computed; condition; body = looped_block (nested env) returned body } ]
  | Check.Loop (Check.Range { counter; limit; lo; hi; body; lengths; guard }) ->
      let defs = ref [] in
      let lo = arithmetic env defs lo in
      let hi = arithmetic env defs hi in
      let env = { env with consts = Consts.add limit hi env.consts } in
      let hoisted =
        match lengths with
        | Check.Lengths_of_its_body Check.Some_length_may_change -> []
        | Check.Lengths_of_its_body (Check.Every_length_fixed indexed) ->
            List.map (fun (Check.Some_held held) -> Hoisted (held, elements_of env defs held)) indexed
        | Check.Lengths_fixed_outside -> env.hoisted
      in
      let env = { env with hoisted } in
      let range body =
        let value = Value.make (fresh env.numbering) (Value.scalar lo) in
        let proving = { counter; pairs = [] } in
        let inner = nested { env with consts = Consts.add counter value env.consts; ranges = proving :: env.ranges } in
        let body = looped_block inner returned body in
        let proved = List.rev_map (fun (Proved_pair (_, at)) -> at) proving.pairs in
        [ Range { counter = value; lo; hi; proved; body } ]
      in
      match guard with
      | Check.Unguarded ->
          let code = range body in
          computes defs @ code
      | Check.Guarded_by found ->
          let holds, fast = Check.guarded_loop ~limit found body in
          let condition = Compared (comparison env defs holds) in
          let chosen = range fast in
          let otherwise = range body in
          computes defs @ [ If { condition; chosen; otherwise } ]

let never_returned _ _ n = never n

let rec valued_body : type k. env -> k Check.expr Check.returning_block -> k valued_body =
 fun env { Check.earlier; last } ->
  let code, env = block env expr earlier in
  let defs = ref [] in
  match last with
  | Check.Ends_with_return value ->
      let given = expr env defs value in
      { earlier = code @ computes defs; last = Ends_with_return given }
  | Check.Ends_with_if { condition = tested; chosen; otherwise } ->
      let condition = condition env defs tested in
      let chosen = valued_body (nested env) chosen in
      let otherwise = valued_body (nested env) otherwise in
      { earlier = code @ computes defs; last = Ends_with_if { condition; chosen; otherwise } }

let empty inlined fixed =
  {
    inlined;
    numbering = { temporaries = 0; variables = 0; known = Slots.empty };
    consts = Consts.empty;
    lets = Lets.empty;
    arrays = Array_parameters.empty;
    hoisted = [];
    ranges = [];
    established = { checks = Operands.empty; values = Computed.empty };
    fixed;
  }

let func inlined hoisting fixed f =
  let env = empty inlined fixed in
  let bound (env, parameters) = function
    | Check.Scalar_parameter local ->
        let value = Value.make (fresh env.numbering) (Check.Local.scalar local) in
        ({ env with consts = Consts.add local value env.consts }, Scalar_parameter value :: parameters)
    | Check.Array_parameter local ->
        let found = Header.make (fresh env.numbering) (Check.held_scalar (Check.Local_held local)) in
        ({ env with arrays = Array_parameters.add local found env.arrays }, Array_parameter found :: parameters)
  in
  let env, parameters = List.fold_left bound (env, []) (Check.function_parameters f) in
  let parameters = List.rev parameters in
  let entry = ref [] in
  let hoisted =
    match hoisting with
    | Per_range -> []
    | Function_wide -> (
        match Check.function_body_lengths f with
        | Check.Every_length_fixed indexed -> List.map (fun (Check.Some_held held) -> Hoisted (held, elements_of env entry held)) indexed
        | Check.Some_length_may_change -> [])
  in
  let env = { env with hoisted } in
  match f with
  | Check.Valued { id; body = Check.Valued_returns_anywhere returning } ->
      let { earlier; last } = valued_body env returning in
      Valued { id = func_of env id; parameters; body = { earlier = computes entry @ earlier; last } }
  | Check.Valued { id; body = Check.Valued_returns_at_end { statements; gives } } ->
      let code, env = block env never_returned statements in
      let defs = ref [] in
      let given = expr env defs gives in
      Valued { id = func_of env id; parameters; body = { earlier = computes entry @ code @ computes defs; last = Ends_with_return given } }
  | Check.Void { id; body = Check.Void_returns_anywhere statements } ->
      Void { id = func_of env id; parameters; body = computes entry @ fst (block env (fun _ _ () -> ()) statements) }
  | Check.Void { id; body = Check.Void_returns_at_end statements } ->
      Void { id = func_of env id; parameters; body = computes entry @ fst (block env never_returned statements) }

let main inlined fixed tops =
  let lowered_top (env, items) = function
    | Check.Set_global { global; init } ->
        let defs = ref [] in
        let value = expr env defs init in
        (env, items @ List.rev_map (fun d -> Main_statement (Compute d)) !defs @ [ Set_global { global = global_of global; value } ])
    | Check.Set_array_global { global; elements } ->
        let defs = ref [] in
        let values = List.map (expr env defs) elements in
        (env, items @ List.rev_map (fun d -> Main_statement (Compute d)) !defs @ [ Set_array_global { global = array_global_of global; elements = values } ])
    | Check.Statement s ->
        let code, env = block env never_returned [ s ] in
        (env, items @ List.map (fun s -> Main_statement s) code)
  in
  snd (List.fold_left lowered_top (empty inlined fixed, []) tops)

module Walk_lowered_program_to_verify_each_value_is_defined_once_and_used_in_scope = struct
  module Ints = Set.Make (Int)

  type verifying = { mutable ever : Ints.t; where : string }
  type scope = { verifying : verifying; visible : Ints.t }

  let fresh where = { verifying = { ever = Ints.empty; where }; visible = Ints.empty }

  let defined s index =
    if Ints.mem index s.verifying.ever then invalid_arg ("Lower: value " ^ string_of_int index ^ " is defined twice in " ^ s.verifying.where);
    s.verifying.ever <- Ints.add index s.verifying.ever;
    { s with visible = Ints.add index s.visible }

  let used s index =
    if not (Ints.mem index s.visible) then invalid_arg ("Lower: value " ^ string_of_int index ^ " in " ^ s.verifying.where ^ " is used where no definition of it is in scope")

  let value s v = used s (Value.index v)
  let header s h = used s (Header.index h)
  let elements s e = used s (Elements.index e)
  let bounded s b = used s (Bounded.index b)
  let argument s = function Scalar_argument v -> value s v | Array_argument h -> header s h
  let comparison s (Compare (_, left, right)) = value s left; value s right

  let defined_index : type t. t -> t operation -> int =
   fun found -> function
    | Constant _ -> Value.index found
    | F64_constant _ -> Value.index found
    | Get _ -> Value.index found
    | Read_global _ -> Value.index found
    | Arithmetic _ -> Value.index found
    | Negate _ -> Value.index found
    | Call _ -> Value.index found
    | Sqrt _ -> Value.index found
    | To_f64 _ -> Value.index found
    | Widened _ -> Value.index found
    | Rounded_to_i64 _ -> Value.index found
    | Choose _ -> Value.index found
    | Length _ -> Value.index found
    | Element_at _ -> Value.index found
    | Offset _ -> Value.index found
    | Global_header _ -> Header.index found
    | Choose_header _ -> Header.index found
    | Elements_pointer _ -> Elements.index found
    | Fixed_elements _ -> Elements.index found
    | Bounds_checked _ -> Bounded.index found
    | Known_in_bounds _ -> Bounded.index found

  let rec operation : type t. scope -> t operation -> unit =
   fun s -> function
    | Constant _ | F64_constant _ | Get _ | Read_global _ | Global_header _ | Fixed_elements _ -> ()
    | Arithmetic { operator = _; left; right } -> value s left; value s right
    | Negate v -> value s v
    | Call { func = _; arguments } -> List.iter (argument s) arguments
    | Sqrt v -> value s v
    | To_f64 v -> value s v
    | Widened { argument = v; wider = _ } -> value s v
    | Rounded_to_i64 { argument = v; rounding = _ } -> value s v
    | Choose { condition = tested; chosen; otherwise } ->
        condition s tested;
        value (definitions s chosen.computed) chosen.gives;
        value (definitions s otherwise.computed) otherwise.gives
    | Choose_header { condition = tested; chosen; otherwise } ->
        condition s tested;
        header (definitions s chosen.computed) chosen.gives;
        header (definitions s otherwise.computed) otherwise.gives
    | Length h -> header s h
    | Elements_pointer h -> header s h
    | Bounds_checked { index; header = h } -> value s index; header s h
    | Known_in_bounds v -> value s v
    | Element_at { elements = e; at } -> elements s e; bounded s at
    | Offset { index; by = _ } -> bounded s index

  and definition s (Define (found, op)) =
    operation s op;
    defined s (defined_index found op)

  and definitions s found = List.fold_left definition s found

  and condition s = function
    | Compared compared -> comparison s compared
    | And (left, right) | Or (left, right) ->
        condition s left;
        condition (definitions s right.computed) right.gives
    | Not negated -> condition s negated

  let rec statements : type r j. (scope -> r -> unit) -> scope -> (r, j) statement list -> scope =
   fun returned s found -> List.fold_left (statement returned) s found

  and statement : type r j. (scope -> r -> unit) -> scope -> (r, j) statement -> scope =
   fun returned s -> function
    | Compute d -> definition s d
    | Set (_, v) -> value s v; s
    | Set_element { elements = e; at; value = v } -> elements s e; bounded s at; value s v; s
    | Push { header = h; value = v } -> header s h; value s v; s
    | Print { ending = _; value = v } -> value s v; s
    | Draw_line { x1; y1; x2; y2 } -> List.iter (value s) [ x1; y1; x2; y2 ]; s
    | Expect { at = _; relation = _; actual; expected } -> value s actual; value s expected; s
    | Run { func = _; arguments } -> List.iter (argument s) arguments; s
    | If { condition = tested; chosen; otherwise } ->
        condition s tested;
        ignore (statements returned s chosen);
        ignore (statements returned s otherwise);
        s
    | While { computed; condition = tested; body } ->
        let inner = definitions s computed in
        condition inner tested;
        ignore (statements returned inner body);
        s
    | Range { counter; lo; hi; proved; body } ->
        value s lo;
        value s hi;
        let inner = List.fold_left (fun inner b -> defined inner (Bounded.index b)) (defined s (Value.index counter)) proved in
        ignore (statements returned inner body);
        s
    | Return r -> returned s r; s
    | Loop_jump _ -> s

  let rec valued_body : type k. scope -> k valued_body -> unit =
   fun s { earlier; last } ->
    let s = statements value s earlier in
    match last with
    | Ends_with_return v -> value s v
    | Ends_with_if { condition = tested; chosen; otherwise } ->
        condition s tested;
        valued_body s chosen;
        valued_body s otherwise

  let parameter s = function Scalar_parameter v -> defined s (Value.index v) | Array_parameter h -> defined s (Header.index h)

  let func = function
    | Valued { id; parameters; body } ->
        let s = fresh ("function " ^ string_of_int (Func.index id)) in
        valued_body (List.fold_left parameter s parameters) body
    | Void { id; parameters; body } ->
        let s = fresh ("function " ^ string_of_int (Func.index id)) in
        ignore (statements (fun _ () -> ()) (List.fold_left parameter s parameters) body)

  let top s = function
    | Set_global { global = _; value = v } -> value s v; s
    | Set_array_global { global = _; elements = found } -> List.iter (value s) found; s
    | Main_statement found -> statement (fun _ n -> never n) s found

  let walk { functions; main; globals = _ } =
    List.iter func functions;
    ignore (List.fold_left top (fresh "main") main)
end

let program ~hoisting inlined =
  let ({ Check.functions; main = tops } as checked) = Check.Inlined.program inlined in
  let fixed = List.fold_left (fun found { Check.global; length } -> Slots.add global length found) Slots.empty (Check.fixed_lengths checked) in
  let lowered = { functions = List.map (func inlined hoisting fixed) functions; main = main inlined fixed tops; globals = Check.main_globals checked } in
  Walk_lowered_program_to_verify_each_value_is_defined_once_and_used_in_scope.walk lowered;
  lowered

let operation_name : type t. t operation -> string = function
  | Constant _ -> "Constant"
  | F64_constant _ -> "F64_constant"
  | Get _ -> "Get"
  | Read_global _ -> "Read_global"
  | Arithmetic _ -> "Arithmetic"
  | Negate _ -> "Negate"
  | Call _ -> "Call"
  | Sqrt _ -> "Sqrt"
  | To_f64 _ -> "To_f64"
  | Widened _ -> "Widened"
  | Rounded_to_i64 _ -> "Rounded_to_i64"
  | Choose _ -> "Choose"
  | Global_header _ -> "Global_header"
  | Choose_header _ -> "Choose_header"
  | Length _ -> "Length"
  | Elements_pointer _ -> "Elements_pointer"
  | Fixed_elements _ -> "Fixed_elements"
  | Bounds_checked _ -> "Bounds_checked"
  | Known_in_bounds _ -> "Known_in_bounds"
  | Element_at _ -> "Element_at"
  | Offset _ -> "Offset"

let statement_name : type r j. (r, j) statement -> string = function
  | Compute _ -> "Compute"
  | Set _ -> "Set"
  | Set_element _ -> "Set_element"
  | Push _ -> "Push"
  | Print _ -> "Print"
  | Draw_line _ -> "Draw_line"
  | Expect _ -> "Expect"
  | Run _ -> "Run"
  | If _ -> "If"
  | While _ -> "While"
  | Range _ -> "Range"
  | Return _ -> "Return"
  | Loop_jump _ -> "Loop_jump"

let condition_name = function Compared _ -> "Compared" | And _ -> "And" | Or _ -> "Or" | Not _ -> "Not"

let rec definitions_named found definitions = List.fold_left definition_named found definitions

and definition_named found (Define (_, operation)) =
  let found = operation_name operation :: found in
  match operation with
  | Choose { condition; chosen; otherwise } -> definitions_named (definitions_named (condition_named found condition) chosen.computed) otherwise.computed
  | Choose_header { condition; chosen; otherwise } -> definitions_named (definitions_named (condition_named found condition) chosen.computed) otherwise.computed
  | Constant _ | F64_constant _ | Get _ | Read_global _ | Arithmetic _ | Negate _ | Call _ | Sqrt _ | To_f64 _ | Widened _ | Rounded_to_i64 _
  | Global_header _ | Length _ | Elements_pointer _ | Fixed_elements _ | Bounds_checked _ | Known_in_bounds _ | Element_at _ | Offset _ ->
      found

and condition_named found condition =
  let found = condition_name condition :: found in
  match condition with
  | Compared _ -> found
  | And (left, right) | Or (left, right) -> condition_named (definitions_named (condition_named found left) right.computed) right.gives
  | Not negated -> condition_named found negated

let rec statements_named : type r j. string list -> (r, j) statement list -> string list = fun found statements -> List.fold_left statement_named found statements

and statement_named : type r j. string list -> (r, j) statement -> string list =
 fun found s ->
  let found = statement_name s :: found in
  match s with
  | Compute d -> definition_named found d
  | If { condition; chosen; otherwise } -> statements_named (statements_named (condition_named found condition) chosen) otherwise
  | While { computed; condition; body } -> statements_named (condition_named (definitions_named found computed) condition) body
  | Range { counter = _; lo = _; hi = _; proved = _; body } -> statements_named found body
  | Set _ | Set_element _ | Push _ | Print _ | Draw_line _ | Expect _ | Run _ | Return _ | Loop_jump _ -> found

let valued_end_name : type k. k valued_end -> string = function Ends_with_return _ -> "Ends_with_return" | Ends_with_if _ -> "Ends_with_if"

let rec valued_named : type k. string list -> k valued_body -> string list =
 fun found { earlier; last } ->
  let found = statements_named found earlier in
  let found = valued_end_name last :: found in
  match last with
  | Ends_with_return _ -> found
  | Ends_with_if { condition; chosen; otherwise } -> valued_named (valued_named (condition_named found condition) chosen) otherwise

let constructors_held { functions; main; globals = _ } =
  let in_function found = function
    | Valued { id = _; parameters = _; body } -> valued_named found body
    | Void { id = _; parameters = _; body } -> statements_named found body
  in
  let in_top found = function
    | Main_statement s -> statement_named found s
    | Set_global _ | Set_array_global _ -> found
  in
  List.sort_uniq compare (List.fold_left in_top (List.fold_left in_function [] functions) main)
