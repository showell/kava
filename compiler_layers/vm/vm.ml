
type op =
  | Constant of Int64.t
  | Load of int
  | Store of int
  | Load_global of int
  | Store_global of int
  | New_array of { index : int; count : int }
  | Index_array
  | Store_index
  | Array_length
  | Push_array
  | Fail_unless_same_length
  | Add of Vocabulary.some_scalar
  | Subtract of Vocabulary.some_scalar
  | Multiply of Vocabulary.some_scalar
  | Divide of Vocabulary.some_scalar
  | Remainder of Vocabulary.integer
  | Sqrt
  | To_f64 of Vocabulary.integer
  | Round_to_i64 of Vocabulary.rounding
  | Negate of Vocabulary.some_scalar
  | Print of { number : Vocabulary.some_scalar; ending : Vocabulary.ending }
  | Line
  | Call of int
  | Return
  | Leave
  | Choose of { number : Vocabulary.some_scalar; relation : Vocabulary.relation; chosen : op list; otherwise : op list }
  | While of { number : Vocabulary.some_scalar; relation : Vocabulary.relation; test : op list; body : op list }
  | Expect of { number : Vocabulary.some_scalar; relation : Vocabulary.relation; at : Vocabulary.position }

type leaves = Leaves_value | Leaves_nothing
type body = { arguments : int; leaves : leaves; slots : int; ops : op list }
type code = { functions : body list; main : body; globals : int; arrays : int }
type undecodable = { at_byte : int }
type piece = Printed of string | Drew of { x1 : Int64.t; y1 : Int64.t; x2 : Int64.t; y2 : Int64.t }
type outcome = Finished of piece list | Trapped of piece list * Vocabulary.trap | Failed of piece list * string | Broken of piece list * string

let piece_text = function
  | Printed text -> text
  | Drew { x1; y1; x2; y2 } -> Vocabulary.line_start ^ String.concat Vocabulary.line_between (List.map Vocabulary.f64_text [ x1; y1; x2; y2 ]) ^ "\n"

let slot local = Check.Frame_slot.index (Check.Local.frame_slot local)

let type_byte = function
  | Vocabulary.U8 -> '\000'
  | Vocabulary.U32 -> '\001'
  | Vocabulary.I32 -> '\002'
  | Vocabulary.U64 -> '\003'
  | Vocabulary.I64 -> '\004'

let byte_type byte = List.find_opt (fun integer -> type_byte integer = byte) Vocabulary.integers
let number_byte = function Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer) -> type_byte integer | Vocabulary.Some_scalar Vocabulary.F64_scalar -> '\005'
let numbers = List.map (fun integer -> Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer)) Vocabulary.integers @ [ Vocabulary.Some_scalar Vocabulary.F64_scalar ]
let byte_number byte = List.find_opt (fun number -> number_byte number = byte) numbers

let relation_byte = function
  | Vocabulary.Less -> '\000'
  | Vocabulary.Less_equal -> '\001'
  | Vocabulary.Greater -> '\002'
  | Vocabulary.Greater_equal -> '\003'
  | Vocabulary.Equal -> '\004'
  | Vocabulary.Not_equal -> '\005'

let byte_relation byte = List.find_opt (fun relation -> relation_byte relation = byte) Vocabulary.relations

let ending_byte = function Vocabulary.Newline -> '\000' | Vocabulary.Same_line -> '\001'
let byte_ending byte = List.find_opt (fun ending -> ending_byte ending = byte) Vocabulary.endings
let rounding_byte = function Vocabulary.Ties_to_even -> '\000' | Vocabulary.Toward_zero -> '\001'
let byte_rounding byte = List.find_opt (fun rounding -> rounding_byte rounding = byte) Vocabulary.roundings

let op_of : type k. k Vocabulary.operator -> k Vocabulary.scalar -> op =
 fun operator scalar ->
  match operator with
  | Vocabulary.Add -> Add (Vocabulary.Some_scalar scalar)
  | Vocabulary.Subtract -> Subtract (Vocabulary.Some_scalar scalar)
  | Vocabulary.Multiply -> Multiply (Vocabulary.Some_scalar scalar)
  | Vocabulary.Divide -> Divide (Vocabulary.Some_scalar scalar)
  | Vocabulary.Remainder -> ( match scalar with Vocabulary.Integer_scalar integer -> Remainder integer)

let reference = function
  | Check.Local_held local -> [ Load (Check.Frame_slot.index (Check.Array_local.frame_slot local)) ]
  | Check.Global_held global -> [ Constant (Int64.of_int (Check.Array_global.index global)) ]

let rec operand : type k. k Check.operand -> op list = function
  | Check.Constant value -> [ Constant (Vocabulary.value_bits value) ]
  | Check.F64_constant f -> [ Constant (Vocabulary.F64.bits f) ]
  | Check.To_f64 argument -> (
      expr argument @ match Check.expr_scalar argument with Vocabulary.Integer_scalar integer -> [ To_f64 integer ])
  | Check.Widened { argument; wider = _ } -> expr argument
  | Check.Rounded_to_i64 { argument; rounding } -> expr argument @ [ Round_to_i64 rounding ]
  | Check.Negate negated -> arithmetic negated @ [ Negate (Vocabulary.Some_scalar (Check.arithmetic_scalar negated)) ]
  | Check.Sqrt argument -> expr argument @ [ Sqrt ]
  | Check.Read local -> [ Load (slot local) ]
  | Check.Read_global global -> [ Load_global (Check.Global.index global) ]
  | Check.Call { func; arguments } -> List.concat_map argument arguments @ [ Call (Check.Func.index func) ]
  | Check.Index { held; index } -> reference held @ arithmetic index @ [ Index_array ]
  | Check.Index_proved proof -> reference (Check.Proof.held proof) @ [ Load (slot (Check.Proof.counter proof)); Index_array ]
  | Check.Length held -> reference held @ [ Array_length ]
  | Check.Chosen { condition; chosen; otherwise } -> expr (Check.Choose { condition; chosen; otherwise })

and argument = function
  | Check.Scalar_argument { parameter = _; value } -> expr value
  | Check.Array_argument { parameter = _; array } -> array_expr array

and array_expr : type k. k Check.array_expr -> op list = function
  | Check.Held held -> reference held
  | Check.Choose_held { condition; chosen; otherwise } ->
      let number, relation, test = comparison condition in
      test @ [ Choose { number; relation; chosen = array_expr chosen; otherwise = array_expr otherwise } ]

and arithmetic : type k. k Check.arithmetic -> op list = function
  | Check.Operand o -> operand o
  | Check.Binary (operator, left, right) -> arithmetic left @ arithmetic right @ [ op_of operator (Check.arithmetic_scalar left) ]

and expr : type k. k Check.expr -> op list = function
  | Check.Arithmetic s -> arithmetic s
  | Check.Choose { condition; chosen; otherwise } ->
      let number, relation, test = comparison condition in
      test @ [ Choose { number; relation; chosen = expr chosen; otherwise = expr otherwise } ]

and comparison = function
  | Check.Compare (relation, left, right) -> (Vocabulary.Some_scalar (Check.arithmetic_scalar left), relation, arithmetic left @ arithmetic right)

let store local value = expr value @ [ Store (slot local) ]
let initialized (Check.Store { local; init }) = store local init

let rec step base enclosing returning = function
  | Check.If { condition; chosen; otherwise } ->
      let number, relation, test = comparison condition in
      test
      @ [ Choose
            {
              number;
              relation;
              chosen = List.concat_map (statement base enclosing returning) chosen;
              otherwise = List.concat_map (statement base enclosing returning) otherwise;
            } ]
  | Check.Print { ending; value } -> (
      expr value @ [ Print { number = Vocabulary.Some_scalar (Check.expr_scalar value); ending } ])
  | Check.Draw_line { x1; y1; x2; y2 } -> expr x1 @ expr y1 @ expr x2 @ expr y2 @ [ Line ]
  | Check.Assign { local; value } -> store (Check.Let_local.local local) value
  | Check.Assign_index { held; index; value } -> reference held @ arithmetic index @ expr value @ [ Store_index ]
  | Check.Assign_proved { proof; value } ->
      reference (Check.Proof.held proof) @ [ Load (slot (Check.Proof.counter proof)) ] @ expr value @ [ Store_index ]
  | Check.Push { held; value } -> reference held @ expr value @ [ Push_array ]
  | Check.Expect { at; relation; actual; expected } ->
      arithmetic actual @ arithmetic expected
      @ [ Expect { number = Vocabulary.Some_scalar (Check.arithmetic_scalar actual); relation; at } ]
  | Check.Run { func; arguments } -> List.concat_map argument arguments @ [ Call (Check.Func.index func) ]
  | Check.Return r -> returning r
  | Check.Loop found -> loop base enclosing returning found

and looped base enclosing returning = function
  | Check.Bind_each found -> initialized found
  | Check.Each s -> step base enclosing returning s

and while_loop base enclosing returning lengths_checked condition body stepped =
  let number, relation, test = comparison condition in
  [ While { number; relation; test = lengths_checked @ test; body = List.concat_map (looped base enclosing returning) body @ stepped } ]

and loop base enclosing returning = function
  | Check.While { condition; body } -> while_loop base enclosing returning [] condition body []
  | Check.Range { counter; limit; lo; hi; body; lengths; guard } -> (
      let recording, fixed =
        match lengths with
        | Check.Lengths_of_its_body Check.Some_length_may_change -> ([], [])
        | Check.Lengths_of_its_body (Check.Every_length_fixed indexed) -> (indexed, indexed)
        | Check.Lengths_fixed_outside -> ([], enclosing)
      in
      let lengths_at arrays ops =
        List.concat (List.mapi (fun k found -> match found with Check.Some_held held -> reference held @ [ Array_length ] @ ops (base + k)) arrays)
      in
      let recorded = lengths_at recording (fun s -> [ Store s ]) in
      let lengths_checked = lengths_at fixed (fun s -> [ Load s; Fail_unless_same_length ]) in
      let range body = Check.range_loop ~counter ~limit ~lo ~hi body in
      let lowered { Check.set_counter = _; set_limit = _; condition; body; step } =
        let stepped = match step with Some { Check.counter; next } -> store counter next | None -> [] in
        while_loop base fixed returning lengths_checked condition body stepped
      in
      let checked = range body in
      initialized checked.Check.set_counter
      @ initialized checked.Check.set_limit
      @ recorded
      @
      match guard with
      | Check.Unguarded -> lowered checked
      | Check.Guarded_by guard ->
          let holds, fast = Check.guarded_loop ~limit guard body in
          let number, relation, test = comparison holds in
          test @ [ Choose { number; relation; chosen = lowered (range fast); otherwise = lowered checked } ])

and statement base enclosing returning = function
  | Check.Bind found -> initialized found
  | Check.Step s -> step base enclosing returning s

let returned value = expr value @ [ Return ]
let left () = [ Leave ]
let top base = function
  | Check.Set_global { global; init } -> expr init @ [ Store_global (Check.Global.index global) ]
  | Check.Set_array_global { global; elements } ->
      List.concat_map expr elements @ [ New_array { index = Check.Array_global.index global; count = List.length elements } ]
  | Check.Statement s -> statement base [] Vocabulary.never s

let lower ({ Check.functions; main } as checked) =
  let frame f leaves ops =
    { arguments = List.length (Check.function_parameters f); leaves; slots = Check.function_locals f + Check.function_most_indexed f; ops }
  in
  {
    functions =
      List.map
        (fun f ->
          match f with
          | Check.Valued { id = _; body = Check.Valued_returns_anywhere body } ->
              frame f Leaves_value (List.concat_map (statement (Check.function_locals f) [] returned) body)
          | Check.Void { id = _; body = Check.Void_returns_anywhere body } -> frame f Leaves_nothing (List.concat_map (statement (Check.function_locals f) [] left) body)
          | Check.Valued { id = _; body = Check.Valued_returns_at_end { statements = body; gives } } ->
              frame f Leaves_value (List.concat_map (statement (Check.function_locals f) [] Vocabulary.never) body @ returned gives)
          | Check.Void { id = _; body = Check.Void_returns_at_end body } -> frame f Leaves_nothing (List.concat_map (statement (Check.function_locals f) [] Vocabulary.never) body))
        functions;
    main =
      {
        arguments = 0;
        leaves = Leaves_nothing;
        slots = Check.main_locals checked + Check.main_most_indexed checked;
        ops = List.concat_map (top (Check.main_locals checked)) main;
      };
    globals = Check.main_globals checked;
    arrays = List.length (Check.main_arrays checked);
  }

type opcode =
  | Op_constant
  | Op_load
  | Op_store
  | Op_load_global
  | Op_store_global
  | Op_new_array
  | Op_index_array
  | Op_store_index
  | Op_array_length
  | Op_push_array
  | Op_fail_unless_same_length
  | Op_add
  | Op_subtract
  | Op_multiply
  | Op_divide
  | Op_remainder
  | Op_sqrt
  | Op_to_f64
  | Op_round_to_i64
  | Op_negate
  | Op_print
  | Op_line
  | Op_call
  | Op_return
  | Op_leave
  | Op_choose
  | Op_while
  | Op_expect

let opcode = function
  | Constant _ -> Op_constant
  | Load _ -> Op_load
  | Store _ -> Op_store
  | Load_global _ -> Op_load_global
  | Store_global _ -> Op_store_global
  | New_array _ -> Op_new_array
  | Index_array -> Op_index_array
  | Store_index -> Op_store_index
  | Array_length -> Op_array_length
  | Push_array -> Op_push_array
  | Fail_unless_same_length -> Op_fail_unless_same_length
  | Add _ -> Op_add
  | Subtract _ -> Op_subtract
  | Multiply _ -> Op_multiply
  | Divide _ -> Op_divide
  | Remainder _ -> Op_remainder
  | Sqrt -> Op_sqrt
  | To_f64 _ -> Op_to_f64
  | Round_to_i64 _ -> Op_round_to_i64
  | Negate _ -> Op_negate
  | Print _ -> Op_print
  | Line -> Op_line
  | Call _ -> Op_call
  | Return -> Op_return
  | Leave -> Op_leave
  | Choose _ -> Op_choose
  | While _ -> Op_while
  | Expect _ -> Op_expect

let opcode_byte = function
  | Op_constant -> '\001'
  | Op_load -> '\002'
  | Op_store -> '\003'
  | Op_load_global -> '\016'
  | Op_store_global -> '\017'
  | Op_new_array -> '\018'
  | Op_index_array -> '\019'
  | Op_store_index -> '\020'
  | Op_array_length -> '\021'
  | Op_push_array -> '\022'
  | Op_fail_unless_same_length -> '\028'
  | Op_add -> '\004'
  | Op_subtract -> '\006'
  | Op_multiply -> '\010'
  | Op_divide -> '\011'
  | Op_remainder -> '\012'
  | Op_sqrt -> '\023'
  | Op_to_f64 -> '\024'
  | Op_round_to_i64 -> '\025'
  | Op_negate -> '\026'
  | Op_print -> '\005'
  | Op_line -> '\027'
  | Op_call -> '\007'
  | Op_return -> '\014'
  | Op_leave -> '\015'
  | Op_choose -> '\008'
  | Op_while -> '\009'
  | Op_expect -> '\013'

let opcode_after = function
  | Op_constant -> Some Op_load
  | Op_load -> Some Op_store
  | Op_store -> Some Op_load_global
  | Op_load_global -> Some Op_store_global
  | Op_store_global -> Some Op_new_array
  | Op_new_array -> Some Op_index_array
  | Op_index_array -> Some Op_store_index
  | Op_store_index -> Some Op_array_length
  | Op_array_length -> Some Op_push_array
  | Op_push_array -> Some Op_fail_unless_same_length
  | Op_fail_unless_same_length -> Some Op_add
  | Op_add -> Some Op_subtract
  | Op_subtract -> Some Op_multiply
  | Op_multiply -> Some Op_divide
  | Op_divide -> Some Op_remainder
  | Op_remainder -> Some Op_sqrt
  | Op_sqrt -> Some Op_to_f64
  | Op_to_f64 -> Some Op_round_to_i64
  | Op_round_to_i64 -> Some Op_negate
  | Op_negate -> Some Op_print
  | Op_print -> Some Op_line
  | Op_line -> Some Op_call
  | Op_call -> Some Op_return
  | Op_return -> Some Op_leave
  | Op_leave -> Some Op_choose
  | Op_choose -> Some Op_while
  | Op_while -> Some Op_expect
  | Op_expect -> None

let opcodes = Vocabulary.listed opcode_after Op_constant
let byte_opcode byte = List.find_opt (fun o -> opcode_byte o = byte) opcodes

let rec held_opcodes ops =
  List.concat_map
    (fun op ->
      opcode op
      ::
      (match op with
      | Choose { number = _; relation = _; chosen; otherwise } -> held_opcodes chosen @ held_opcodes otherwise
      | While { number = _; relation = _; test; body } -> held_opcodes test @ held_opcodes body
      | Constant _ | Load _ | Store _ | Load_global _ | Store_global _ | New_array _ | Index_array | Store_index | Array_length
      | Push_array | Fail_unless_same_length | Add _ | Subtract _ | Multiply _ | Divide _ | Remainder _ | Sqrt | To_f64 _ | Round_to_i64 _ | Negate _
      | Print _ | Line | Call _ | Return | Leave | Expect _ ->
          []))
    ops

let code_opcodes { functions; main; globals = _; arrays = _ } =
  List.concat_map (fun { arguments = _; leaves = _; slots = _; ops } -> held_opcodes ops) (functions @ [ main ])

let u32 bytes n = Buffer.add_int32_le bytes (Int32.of_int n)

let rec encode_ops bytes ops =
  List.iter
    (fun op ->
      Buffer.add_char bytes (opcode_byte (opcode op));
      match op with
      | Constant n -> Buffer.add_int64_le bytes n
      | Load slot | Store slot -> u32 bytes slot
      | Load_global g | Store_global g -> u32 bytes g
      | New_array { index; count } ->
          u32 bytes index;
          u32 bytes count
      | Index_array | Store_index | Array_length | Push_array | Fail_unless_same_length | Line | Return | Leave -> ()
      | Add n | Subtract n | Multiply n | Divide n | Negate n -> Buffer.add_char bytes (number_byte n)
      | Remainder w | To_f64 w -> Buffer.add_char bytes (type_byte w)
      | Round_to_i64 rounding -> Buffer.add_char bytes (rounding_byte rounding)
      | Sqrt -> ()
      | Print { number; ending } ->
          Buffer.add_char bytes (number_byte number);
          Buffer.add_char bytes (ending_byte ending)
      | Call f -> u32 bytes f
      | Expect { number; relation; at = { Vocabulary.line; column } } ->
          Buffer.add_char bytes (number_byte number);
          Buffer.add_char bytes (relation_byte relation);
          u32 bytes line;
          u32 bytes column
      | Choose { number; relation; chosen; otherwise } ->
          Buffer.add_char bytes (number_byte number);
          Buffer.add_char bytes (relation_byte relation);
          counted bytes chosen;
          counted bytes otherwise
      | While { number; relation; test; body } ->
          Buffer.add_char bytes (number_byte number);
          Buffer.add_char bytes (relation_byte relation);
          counted bytes test;
          counted bytes body)
    ops

and counted bytes ops =
  let inner = Buffer.create 64 in
  encode_ops inner ops;
  u32 bytes (Buffer.length inner);
  Buffer.add_buffer bytes inner

let encode_body bytes { arguments; leaves; slots; ops } =
  u32 bytes arguments;
  u32 bytes (match leaves with Leaves_value -> 1 | Leaves_nothing -> 0);
  u32 bytes slots;
  counted bytes ops

let encode { functions; main; globals; arrays } =
  let bytes = Buffer.create 256 in
  u32 bytes globals;
  u32 bytes arrays;
  u32 bytes (List.length functions);
  List.iter (encode_body bytes) functions;
  encode_body bytes main;
  Buffer.contents bytes

let run checked = encode (lower checked)
let ( let* ) = Result.bind

exception Trap of Vocabulary.trap

module Growable : sig
  type t

  val make : Int64.t list -> t
  val length : t -> int
  val get : t -> Int64.t -> Int64.t
  val set : t -> Int64.t -> Int64.t -> unit
  val push : t -> Int64.t -> unit
end = struct
  type t = { mutable length : int; mutable elements : Int64.t array }

  let make items =
    let length = List.length items in
    let elements = Array.make (max 1 length) 0L in
    List.iteri (fun k item -> elements.(k) <- item) items;
    { length; elements }

  let length grown = grown.length

  let within grown index =
    if Int64.unsigned_compare index (Int64.of_int grown.length) >= 0 then raise (Trap Vocabulary.Index_out_of_bounds)
    else Int64.to_int index

  let get grown index = grown.elements.(within grown index)
  let set grown index value = grown.elements.(within grown index) <- value

  let larger elements =
    let capacity = Array.length elements in
    if capacity > Sys.max_array_length / 2 then raise (Trap Vocabulary.Out_of_memory)
    else
      match Array.make (2 * capacity) 0L with
      | exception Out_of_memory -> raise (Trap Vocabulary.Out_of_memory)
      | block ->
          Array.blit elements 0 block 0 capacity;
          block

  let push grown value =
    if grown.length = Array.length grown.elements then grown.elements <- larger grown.elements;
    grown.elements.(grown.length) <- value;
    grown.length <- grown.length + 1
end

type reach = Falls of int | Ends
type role = In_main | In_valued | In_void

let rec depth_after ~slots ~globals ~arrays ~arities ~results ~role depth ops =
  match ops with
  | [] -> Some (Falls depth)
  | op :: rest -> (
      let next =
        match op with
        | Constant _ -> Some (Falls (depth + 1))
        | Load s -> if s < slots then Some (Falls (depth + 1)) else None
        | Store s -> if s < slots && depth >= 1 then Some (Falls (depth - 1)) else None
        | Load_global g -> if g < globals then Some (Falls (depth + 1)) else None
        | Store_global g -> if g < globals && depth >= 1 then Some (Falls (depth - 1)) else None
        | New_array { index; count } ->
            if index < arrays && depth >= count then Some (Falls (depth - count)) else None
        | Index_array -> if depth >= 2 then Some (Falls (depth - 1)) else None
        | Store_index -> if depth >= 3 then Some (Falls (depth - 3)) else None
        | Array_length -> if depth >= 1 then Some (Falls depth) else None
        | Push_array -> if depth >= 2 then Some (Falls (depth - 2)) else None
        | Fail_unless_same_length -> if depth >= 2 then Some (Falls (depth - 2)) else None
        | Add (Vocabulary.Some_scalar (Vocabulary.Integer_scalar (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.U64 | Vocabulary.I64)) | Vocabulary.Some_scalar Vocabulary.F64_scalar)
        | Subtract (Vocabulary.Some_scalar (Vocabulary.Integer_scalar (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.U64 | Vocabulary.I64)) | Vocabulary.Some_scalar Vocabulary.F64_scalar)
        | Multiply (Vocabulary.Some_scalar (Vocabulary.Integer_scalar (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.U64 | Vocabulary.I64)) | Vocabulary.Some_scalar Vocabulary.F64_scalar)
        | Divide (Vocabulary.Some_scalar (Vocabulary.Integer_scalar (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.U64 | Vocabulary.I64)) | Vocabulary.Some_scalar Vocabulary.F64_scalar)
        | Remainder (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.U64 | Vocabulary.I64) ->
            if depth >= 2 then Some (Falls (depth - 1)) else None
        | Sqrt | Round_to_i64 (Vocabulary.Ties_to_even | Vocabulary.Toward_zero) | To_f64 (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.U64 | Vocabulary.I64)
        | Negate (Vocabulary.Some_scalar (Vocabulary.Integer_scalar (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.U64 | Vocabulary.I64)) | Vocabulary.Some_scalar Vocabulary.F64_scalar) ->
            if depth >= 1 then Some (Falls depth) else None
        | Print
            {
              number = Vocabulary.Some_scalar (Vocabulary.Integer_scalar (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.U64 | Vocabulary.I64)) | Vocabulary.Some_scalar Vocabulary.F64_scalar;
              ending = Vocabulary.Newline | Vocabulary.Same_line;
            } ->
            if depth >= 1 then Some (Falls (depth - 1)) else None
        | Line -> if depth >= 4 then Some (Falls (depth - 4)) else None
        | Call f ->
            if f < Array.length arities && depth >= arities.(f) then Some (Falls (depth - arities.(f) + results.(f)))
            else None
        | Return -> if role = In_valued && depth >= 1 then Some Ends else None
        | Leave -> if role = In_void then Some Ends else None
        | Expect { number = _; relation = _; at = _ } -> if depth >= 2 then Some (Falls (depth - 2)) else None
        | Choose { number = _; relation = _; chosen; otherwise } -> (
            if depth < 2 then None
            else
              match
                ( depth_after ~slots ~globals ~arrays ~arities ~results ~role (depth - 2) chosen,
                  depth_after ~slots ~globals ~arrays ~arities ~results ~role (depth - 2) otherwise )
              with
              | Some (Falls a), Some (Falls b) -> if a = b then Some (Falls a) else None
              | Some Ends, Some (Falls b) -> Some (Falls b)
              | Some (Falls a), Some Ends -> Some (Falls a)
              | Some Ends, Some Ends -> Some Ends
              | Some _, None | None, Some _ | None, None -> None)
        | While { number = _; relation = _; test; body } -> (
            match (depth_after ~slots ~globals ~arrays ~arities ~results ~role depth test, depth_after ~slots ~globals ~arrays ~arities ~results ~role depth body) with
            | Some (Falls t), Some (Falls b) -> if t = depth + 2 && b = depth then Some (Falls depth) else None
            | Some (Falls t), Some Ends -> if t = depth + 2 then Some (Falls depth) else None
            | Some Ends, Some _ | Some _, None | None, Some _ | None, None -> None)
      in
      match (next, rest) with
      | Some (Falls depth), _ -> depth_after ~slots ~globals ~arrays ~arities ~results ~role depth rest
      | Some Ends, [] -> Some Ends
      | Some Ends, _ :: _ | None, _ -> None)

let read bytes =
  let length = String.length bytes in
  let u32_at i =
    if i < 0 || i + 4 > length then Error { at_byte = i }
    else
      let n = Int32.to_int (String.get_int32_le bytes i) in
      if n < 0 then Error { at_byte = i } else Ok n
  in
  let rec ops i stop acc =
    if i = stop then Ok (List.rev acc)
    else if i > stop then Error { at_byte = i }
    else
      let typed_at j = if j >= stop then None else byte_type bytes.[j] in
      let numbered_at j = if j >= stop then None else byte_number bytes.[j] in
      let related_at j = if j >= stop then None else byte_relation bytes.[j] in
      let ended_at j = if j >= stop then None else byte_ending bytes.[j] in
      let rounded_at j = if j >= stop then None else byte_rounding bytes.[j] in
      let sized make =
        match typed_at (i + 1) with
        | Some integer -> ops (i + 2) stop (make integer :: acc)
        | None -> Error { at_byte = i + 1 }
      in
      let numbered make =
        match numbered_at (i + 1) with
        | Some number -> ops (i + 2) stop (make number :: acc)
        | None -> Error { at_byte = i + 1 }
      in
      let indexed make =
        let* n = u32_at (i + 1) in
        ops (i + 5) stop (make n :: acc)
      in
      match byte_opcode bytes.[i] with
      | Some Op_constant ->
          if i + 9 > stop then Error { at_byte = i }
          else ops (i + 9) stop (Constant (String.get_int64_le bytes (i + 1)) :: acc)
      | Some Op_load -> indexed (fun n -> Load n)
      | Some Op_store -> indexed (fun n -> Store n)
      | Some Op_load_global -> indexed (fun n -> Load_global n)
      | Some Op_store_global -> indexed (fun n -> Store_global n)
      | Some Op_new_array ->
          let* index = u32_at (i + 1) in
          let* count = u32_at (i + 5) in
          if i + 9 > stop then Error { at_byte = i } else ops (i + 9) stop (New_array { index; count } :: acc)
      | Some Op_index_array -> ops (i + 1) stop (Index_array :: acc)
      | Some Op_store_index -> ops (i + 1) stop (Store_index :: acc)
      | Some Op_array_length -> ops (i + 1) stop (Array_length :: acc)
      | Some Op_push_array -> ops (i + 1) stop (Push_array :: acc)
      | Some Op_fail_unless_same_length -> ops (i + 1) stop (Fail_unless_same_length :: acc)
      | Some Op_add -> numbered (fun n -> Add n)
      | Some Op_print -> (
          match (numbered_at (i + 1), ended_at (i + 2)) with
          | Some number, Some ending -> ops (i + 3) stop (Print { number; ending } :: acc)
          | None, _ -> Error { at_byte = i + 1 }
          | Some _, None -> Error { at_byte = i + 2 })
      | Some Op_subtract -> numbered (fun n -> Subtract n)
      | Some Op_multiply -> numbered (fun n -> Multiply n)
      | Some Op_divide -> numbered (fun n -> Divide n)
      | Some Op_remainder -> sized (fun w -> Remainder w)
      | Some Op_sqrt -> ops (i + 1) stop (Sqrt :: acc)
      | Some Op_line -> ops (i + 1) stop (Line :: acc)
      | Some Op_round_to_i64 -> (
          match rounded_at (i + 1) with Some rounding -> ops (i + 2) stop (Round_to_i64 rounding :: acc) | None -> Error { at_byte = i + 1 })
      | Some Op_negate -> numbered (fun n -> Negate n)
      | Some Op_to_f64 -> sized (fun w -> To_f64 w)
      | Some Op_call -> indexed (fun n -> Call n)
      | Some Op_return -> ops (i + 1) stop (Return :: acc)
      | Some Op_leave -> ops (i + 1) stop (Leave :: acc)
      | Some Op_choose -> (
          match (numbered_at (i + 1), related_at (i + 2)) with
          | Some number, Some relation ->
              let* chosen, after = block (i + 3) stop in
              let* otherwise, after = block after stop in
              ops after stop (Choose { number; relation; chosen; otherwise } :: acc)
          | None, _ -> Error { at_byte = i + 1 }
          | Some _, None -> Error { at_byte = i + 2 })
      | Some Op_while -> (
          match (numbered_at (i + 1), related_at (i + 2)) with
          | Some number, Some relation ->
              let* test, after = block (i + 3) stop in
              let* body, after = block after stop in
              ops after stop (While { number; relation; test; body } :: acc)
          | None, _ -> Error { at_byte = i + 1 }
          | Some _, None -> Error { at_byte = i + 2 })
      | Some Op_expect -> (
          match (numbered_at (i + 1), related_at (i + 2)) with
          | Some number, Some relation ->
              let* line = u32_at (i + 3) in
              let* column = u32_at (i + 7) in
              if i + 11 > stop then Error { at_byte = i }
              else ops (i + 11) stop (Expect { number; relation; at = { Vocabulary.line; column } } :: acc)
          | None, _ -> Error { at_byte = i + 1 }
          | Some _, None -> Error { at_byte = i + 2 })
      | None -> Error { at_byte = i }
  and block i stop =
    let* size = u32_at i in
    if i + 4 + size > stop then Error { at_byte = i }
    else
      let* found = ops (i + 4) (i + 4 + size) [] in
      Ok (found, i + 4 + size)
  in
  let* globals = u32_at 0 in
  let* arrays = u32_at 4 in
  let* count = u32_at 8 in
  let body i =
    let* arguments = u32_at i in
    let* flag = u32_at (i + 4) in
    let* slots = u32_at (i + 8) in
    let* ops, after = block (i + 12) length in
    let* leaves = match flag with 1 -> Ok Leaves_value | 0 -> Ok Leaves_nothing | _ -> Error { at_byte = i + 4 } in
    if slots >= arguments then Ok ((i, { arguments; leaves; slots; ops }), after) else Error { at_byte = i }
  in
  let rec functions i left acc =
    if left = 0 then Ok (List.rev acc, i)
    else
      let* found, after = body i in
      functions after (left - 1) (found :: acc)
  in
  let* functions, after = functions 12 count [] in
  let* (main_at, main), after = body after in
  if after <> length then Error { at_byte = after }
  else if main.arguments <> 0 || main.leaves <> Leaves_nothing then Error { at_byte = main_at }
  else
    let arities = Array.of_list (List.map (fun (_, { arguments; leaves = _; slots = _; ops = _ }) -> arguments) functions) in
    let results =
      Array.of_list
        (List.map
           (fun (_, { arguments = _; leaves; slots = _; ops = _ }) ->
             match leaves with Leaves_value -> 1 | Leaves_nothing -> 0)
           functions)
    in
    let fits ~role ~endings (at, { arguments = _; leaves = _; slots; ops }) =
      match depth_after ~slots ~globals ~arrays ~arities ~results ~role 0 ops with
      | Some reach when List.mem reach endings -> Ok ()
      | Some _ | None -> Error { at_byte = at }
    in
    let rec all = function
      | [] -> Ok ()
      | ((_, { arguments = _; leaves; slots = _; ops = _ }) as found) :: rest ->
          let* () =
            match leaves with
            | Leaves_value -> fits ~role:In_valued ~endings:[ Ends ] found
            | Leaves_nothing -> fits ~role:In_void ~endings:[ Ends; Falls 0 ] found
          in
          all rest
    in
    let* () = all functions in
    let* () = fits ~role:In_main ~endings:[ Falls 0 ] (main_at, main) in
    Ok { functions = List.map snd functions; main; globals; arrays }

exception Returned of Int64.t
exception Left

let overflow integer = raise (Trap (Vocabulary.Overflow integer))

let narrow integer result =
  if Int64.compare result (Vocabulary.value_bits (Vocabulary.least integer)) < 0 || Int64.compare result (Vocabulary.value_bits (Vocabulary.largest integer)) > 0
  then overflow integer
  else result

let integer_holds integer relation a b =
  let order =
    match Vocabulary.signedness integer with
    | Vocabulary.Unsigned -> Int64.unsigned_compare a b
    | Vocabulary.Signed -> Int64.compare a b
  in
  match relation with
  | Vocabulary.Less -> order < 0
  | Vocabulary.Less_equal -> order <= 0
  | Vocabulary.Greater -> order > 0
  | Vocabulary.Greater_equal -> order >= 0
  | Vocabulary.Equal -> order = 0
  | Vocabulary.Not_equal -> order <> 0

let f64_holds relation a b =
  let x = Int64.float_of_bits a and y = Int64.float_of_bits b in
  match relation with
  | Vocabulary.Less -> x < y
  | Vocabulary.Less_equal -> x <= y
  | Vocabulary.Greater -> x > y
  | Vocabulary.Greater_equal -> x >= y
  | Vocabulary.Equal -> x = y
  | Vocabulary.Not_equal -> x <> y

let holds number relation a b =
  match number with Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer) -> integer_holds integer relation a b | Vocabulary.Some_scalar Vocabulary.F64_scalar -> f64_holds relation a b

exception Expect_failure of string
exception Claim_broken of string

let add integer a b =
  let sum = Int64.add a b in
  match integer with
  | Vocabulary.I64 -> if Int64.compare (Int64.logand (Int64.logxor a sum) (Int64.logxor b sum)) 0L < 0 then overflow integer else sum
  | Vocabulary.U64 -> if Int64.unsigned_compare sum a < 0 then overflow integer else sum
  | Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 -> narrow integer sum

let subtract integer a b =
  let difference = Int64.sub a b in
  match integer with
  | Vocabulary.I64 ->
      if Int64.compare (Int64.logand (Int64.logxor a b) (Int64.logxor a difference)) 0L < 0 then overflow integer
      else difference
  | Vocabulary.U64 -> if Int64.unsigned_compare a b < 0 then overflow integer else difference
  | Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 -> narrow integer difference

let multiply integer a b =
  let product = Int64.mul a b in
  match integer with
  | Vocabulary.I64 ->
      let wrapped =
        if Int64.equal b (-1L) then Int64.equal a Int64.min_int
        else if Int64.equal b 0L then false
        else not (Int64.equal (Int64.div product b) a)
      in
      if wrapped then overflow integer else product
  | Vocabulary.U64 ->
      if (not (Int64.equal b 0L)) && not (Int64.equal (Int64.unsigned_div product b) a) then overflow integer
      else product
  | Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 -> narrow integer product

let nonzero b = if Int64.equal b 0L then raise (Trap Vocabulary.Division_by_zero)

let quotient integer a b =
  nonzero b;
  match integer with
  | Vocabulary.I64 -> if Int64.equal b (-1L) then (if Int64.equal a Int64.min_int then overflow integer else Int64.neg a) else Int64.div a b
  | Vocabulary.I32 -> if Int64.equal b (-1L) then narrow integer (Int64.neg a) else Int64.div a b
  | Vocabulary.U8 | Vocabulary.U32 | Vocabulary.U64 -> Int64.unsigned_div a b

let remainder integer a b =
  nonzero b;
  match integer with
  | Vocabulary.I64 | Vocabulary.I32 -> if Int64.equal b (-1L) then 0L else Int64.rem a b
  | Vocabulary.U8 | Vocabulary.U32 | Vocabulary.U64 -> Int64.unsigned_rem a b

let text integer value =
  match Vocabulary.signedness integer with
  | Vocabulary.Unsigned -> Printf.sprintf "%Lu" value
  | Vocabulary.Signed -> Int64.to_string value

let shown number value = match number with Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer) -> text integer value | Vocabulary.Some_scalar Vocabulary.F64_scalar -> Vocabulary.f64_text value

let f64 operation a b = Int64.bits_of_float (operation (Int64.float_of_bits a) (Int64.float_of_bits b))

let ties_to_even x =
  let below = Float.floor x in
  let part = x -. below in
  if part > 0.5 then below +. 1.0 else if part < 0.5 then below else if Float.rem below 2.0 = 0.0 then below else below +. 1.0

let rounded_i64 rounding value =
  let x = Int64.float_of_bits value in
  let rounded = match rounding with Vocabulary.Ties_to_even -> ties_to_even x | Vocabulary.Toward_zero -> x in
  if rounded >= -9223372036854775808.0 && rounded < 9223372036854775808.0 then Int64.of_float rounded else raise (Trap Vocabulary.No_i64)

let to_f64 integer value =
  match integer with
  | Vocabulary.U64 when Int64.compare value 0L < 0 ->
      let halved = Int64.logor (Int64.shift_right_logical value 1) (Int64.logand value 1L) in
      Int64.bits_of_float (2.0 *. Int64.to_float halved)
  | Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.U64 | Vocabulary.I64 -> Int64.bits_of_float (Int64.to_float value)

let execute { functions; main; globals; arrays } =
  let functions = Array.of_list functions in
  let globals = Array.make globals 0L in
  let heap = Array.make arrays None in
  let printed = Buffer.create 64 in
  let drawn = ref [] in
  let flushed () =
    if Buffer.length printed > 0 then (
      drawn := Printed (Buffer.contents printed) :: !drawn;
      Buffer.clear printed)
  in
  let pieces () =
    flushed ();
    List.rev !drawn
  in
  let stuck () = failwith "kava_vm: an op found too few values on the stack" in
  let entry reference =
    let made =
      if Int64.compare reference 0L >= 0 && Int64.compare reference (Int64.of_int arrays) < 0 then heap.(Int64.to_int reference)
      else None
    in
    match made with Some elements -> elements | None -> failwith "kava_vm: a reference to no array"
  in
  let rec run depth frame stack = function
    | [] -> stack
    | op :: ops -> run depth frame (step depth frame stack op) ops
  and step depth frame stack = function
    | Constant n -> n :: stack
    | Load slot -> frame.(slot) :: stack
    | Load_global g -> globals.(g) :: stack
    | Store_global g -> (
        match stack with
        | value :: stack ->
            globals.(g) <- value;
            stack
        | [] -> stuck ())
    | Store slot -> (
        match stack with
        | value :: stack ->
            frame.(slot) <- value;
            stack
        | [] -> stuck ())
    | New_array { index; count } -> (
        let rec take left items stack =
          if left = 0 then (items, stack)
          else match stack with value :: stack -> take (left - 1) (value :: items) stack | [] -> stuck ()
        in
        let items, stack = take count [] stack in
        heap.(index) <- Some (Growable.make items);
        stack)
    | Index_array -> (
        match stack with
        | index :: reference :: stack ->
            Growable.get (entry reference) index :: stack
        | [ _ ] | [] -> stuck ())
    | Store_index -> (
        match stack with
        | value :: index :: reference :: stack ->
            Growable.set (entry reference) index value;
            stack
        | [ _; _ ] | [ _ ] | [] -> stuck ())
    | Array_length -> (
        match stack with
        | reference :: stack -> Int64.of_int (Growable.length (entry reference)) :: stack
        | [] -> stuck ())
    | Push_array -> (
        match stack with
        | value :: reference :: stack ->
            Growable.push (entry reference) value;
            stack
        | [ _ ] | [] -> stuck ())
    | Fail_unless_same_length -> (
        match stack with
        | recorded :: now :: stack ->
            if Int64.equal now recorded then stack
            else raise (Claim_broken "kava_vm: a range loop's fixed-lengths claim is broken, which is a bug in kava: a listed array's length changed inside the loop\n")
        | [ _ ] | [] -> stuck ())
    | Add (Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer)) -> binary stack (add integer)
    | Subtract (Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer)) -> binary stack (subtract integer)
    | Multiply (Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer)) -> binary stack (multiply integer)
    | Divide (Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer)) -> binary stack (quotient integer)
    | Add (Vocabulary.Some_scalar Vocabulary.F64_scalar) -> binary stack (f64 ( +. ))
    | Subtract (Vocabulary.Some_scalar Vocabulary.F64_scalar) -> binary stack (f64 ( -. ))
    | Multiply (Vocabulary.Some_scalar Vocabulary.F64_scalar) -> binary stack (f64 ( *. ))
    | Divide (Vocabulary.Some_scalar Vocabulary.F64_scalar) -> binary stack (f64 ( /. ))
    | Remainder integer -> binary stack (remainder integer)
    | Sqrt -> ( match stack with value :: stack -> Int64.bits_of_float (Float.sqrt (Int64.float_of_bits value)) :: stack | [] -> stuck ())
    | To_f64 integer -> ( match stack with value :: stack -> to_f64 integer value :: stack | [] -> stuck ())
    | Round_to_i64 rounding -> ( match stack with value :: stack -> rounded_i64 rounding value :: stack | [] -> stuck ())
    | Negate (Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer)) -> ( match stack with value :: stack -> subtract integer 0L value :: stack | [] -> stuck ())
    | Negate (Vocabulary.Some_scalar Vocabulary.F64_scalar) -> ( match stack with value :: stack -> Int64.logxor value Int64.min_int :: stack | [] -> stuck ())
    | Print { number; ending } -> (
        match stack with
        | value :: stack ->
            Buffer.add_string printed (shown number value);
            (match ending with Vocabulary.Newline -> Buffer.add_char printed '\n' | Vocabulary.Same_line -> ());
            stack
        | [] -> stuck ())
    | Line -> (
        match stack with
        | y2 :: x2 :: y1 :: x1 :: stack ->
            flushed ();
            drawn := Drew { x1; y1; x2; y2 } :: !drawn;
            stack
        | [ _; _; _ ] | [ _; _ ] | [ _ ] | [] -> stuck ())
    | Call f -> (
        if depth >= Vocabulary.depth_limit then raise (Trap Vocabulary.Call_too_deep)
        else
          let { arguments; leaves; slots; ops } = functions.(f) in
          let callee = Array.make slots 0L in
          let rec take left stack =
            if left = 0 then stack
            else
              match stack with
              | value :: stack ->
                  callee.(left - 1) <- value;
                  take (left - 1) stack
              | [] -> stuck ()
          in
          let stack = take arguments stack in
          match run (depth + 1) callee [] ops with
          | exception Returned value -> ( match leaves with Leaves_value -> value :: stack | Leaves_nothing -> stuck ())
          | exception Left -> ( match leaves with Leaves_nothing -> stack | Leaves_value -> stuck ())
          | _ -> ( match leaves with Leaves_nothing -> stack | Leaves_value -> stuck ()))
    | Choose { number; relation; chosen; otherwise } -> (
        match stack with
        | b :: a :: stack -> run depth frame stack (if holds number relation a b then chosen else otherwise)
        | [ _ ] | [] -> stuck ())
    | While { number; relation; test; body } as loop -> (
        match run depth frame stack test with
        | b :: a :: stack ->
            if holds number relation a b then step depth frame (run depth frame stack body) loop else stack
        | [ _ ] | [] -> stuck ())
    | Return -> ( match stack with value :: _ -> raise (Returned value) | [] -> stuck ())
    | Leave -> raise Left
    | Expect { number; relation; at } -> (
        match stack with
        | expected :: actual :: stack ->
            if holds number relation actual expected then stack
            else
              let piece = function
                | Vocabulary.Text text -> text
                | Vocabulary.Got -> shown number actual
                | Vocabulary.Expected -> shown number expected
              in
              raise (Expect_failure (String.concat "" (List.map piece (Vocabulary.expect_message at relation))))
        | [ _ ] | [] -> stuck ())
  and binary stack operation =
    match stack with b :: a :: stack -> operation a b :: stack | [ _ ] | [] -> stuck ()
  in
  match run 0 (Array.make main.slots 0L) [] main.ops with
  | _ -> Finished (pieces ())
  | exception Trap trap -> Trapped (pieces (), trap)
  | exception Expect_failure message -> Failed (pieces (), message)
  | exception Claim_broken message -> Broken (pieces (), message)
