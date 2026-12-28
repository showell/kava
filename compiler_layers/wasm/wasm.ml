type valtype = I32 | I64
type import = Fd_write | Proc_exit
type channel = Out of Vocabulary.ending | Diagnostic
type stream = Stdout | Stderr
type width = One | Four | Eight
type room = { width : width; slots : int }
type routine = Digits of (Vocabulary.signedness * channel) | Trap of Vocabulary.trap | Array_push of width | F64_text | Print_f64 of channel
type func = Host of import | Own of routine | Kava of int
type global = Depth | Global of int
type header = Array_header of Check.some_held | Header_local of int
type elements = Hoisted of int | Behind of header

type instr =
  | I32_const of Int32.t
  | I64_const of Int64.t
  | Array_reference of int
  | Local_get of int
  | Local_set of int
  | Local_tee of int
  | Global_get of global
  | Global_set of global
  | I64_add
  | I64_sub
  | I64_mul
  | I64_eq
  | I64_eqz
  | I64_xor
  | I64_and
  | I64_lt_s
  | I64_lt_u
  | I64_gt_s
  | I64_gt_u
  | I64_le_s
  | I64_le_u
  | I64_ge_s
  | I64_ge_u
  | I64_ne
  | I64_rem_s
  | I64_div_s
  | I64_div_u
  | I64_rem_u
  | I32_add
  | I32_sub
  | I32_gt_s
  | I32_eq
  | I32_or
  | I32_and
  | I32_wrap_i64
  | I32_eqz
  | I32_mul
  | I64_extend_i32_u
  | I64_or
  | I64_shr_u
  | I32_ne
  | I32_lt_u
  | I32_lt_s
  | I32_gt_u
  | I32_ge_u
  | I32_div_u
  | I32_rem_u
  | I32_load8_u
  | F64_add
  | F64_sub
  | F64_mul
  | F64_div
  | F64_sqrt
  | F64_nearest
  | I64_trunc_f64_s
  | F64_eq
  | F64_ne
  | F64_lt
  | F64_gt
  | F64_le
  | F64_ge
  | F64_convert_i64_s
  | F64_convert_i64_u
  | F64_reinterpret_i64
  | I64_reinterpret_f64
  | Print_scratch
  | Memory_grow
  | I32_store of int
  | I32_store8
  | I64_load of int
  | I64_load8_u of int
  | I64_load32_s of int
  | I64_load32_u of int
  | I64_store of int
  | I64_store8 of int
  | I64_store32 of int
  | Call of func
  | Drop
  | Select
  | If of instr list * instr list
  | If_i64 of instr list * instr list
  | If_i32 of instr list * instr list
  | Loop of instr list
  | Block of instr list
  | Br of int
  | Br_if of int
  | Return
  | Unreachable
  | Trap_if of Vocabulary.trap
  | Elements_pointer of header
  | Element_address of { elements : elements; index : int; width : width }
  | Copy_elements of { header : int; block : int; counter : int; length : int; width : width }

type body = { locals : valtype list; code : instr list }

type kava_function = { arguments : int; giving : int; body : body }

let when_true body = If (body, [])

type wasm_module = {
  main : body;
  globals : int;
  arrays : room list;
  functions : (int * kava_function) list;
  digit_routines : ((Vocabulary.signedness * channel) * body) list;
  trap_routines : (Vocabulary.trap * body) list;
  push_routines : (width * body) list;
  text_routine : body;
  print_routines : (channel * body) list;
  messages : string list;
}

let iovec = 0l
let written = 8l
let message_at = 48l
let digits_end = message_at
let scratch = [ I64; I64; I64 ]

let message_offset messages wanted =
  let rec go at = function
    | [] -> failwith "wasm: a text the module's messages never list"
    | text :: rest -> if String.equal text wanted then at else go (Int32.add at (Int32.of_int (String.length text))) rest
  in
  go message_at messages

let outputs =
  Vocabulary.listed (function Out Vocabulary.Newline -> Some (Out Vocabulary.Same_line) | Out Vocabulary.Same_line -> Some Diagnostic | Diagnostic -> None) (Out Vocabulary.Newline)

let channels = List.concat_map (fun channel -> List.map (fun signedness -> (signedness, channel)) Vocabulary.signednesses) outputs

let add_overflow ~a ~b ~result = [ Local_get a; Local_get result; I64_xor; Local_get b; Local_get result; I64_xor ]
let subtract_overflow ~a ~b ~result = [ Local_get a; Local_get b; I64_xor; Local_get a; Local_get result; I64_xor ]

let binary a integer (operator : Vocabulary.integer_valued Vocabulary.operator) =
  let b = a + 1 in
  let result = a + 2 in
  let overflow = Trap_if (Vocabulary.Overflow integer) in
  let minus_one = [ Local_get b; I64_const (-1L); I64_eq ] in
  let nonzero = [ Local_get b; I64_eqz; Trap_if Vocabulary.Division_by_zero ] in
  let computed op = [ Local_get a; Local_get b; op; Local_set result ] in
  let signed_wrap sign = sign ~a ~b ~result @ [ I64_and; I64_const 0L; I64_lt_s; overflow ] in
  let divides_back divide =
    [ Local_get b; I64_eqz;
      If_i32 ([ I32_const 0l ], [ Local_get result; Local_get b; divide; Local_get a; I64_ne ]); overflow ]
  in
  let narrow =
    [ Local_get result; I64_const (Vocabulary.value_bits (Vocabulary.least integer)); I64_lt_s;
      Local_get result; I64_const (Vocabulary.value_bits (Vocabulary.largest integer)); I64_gt_s; I32_or; overflow ]
  in
  let unsigned_narrow =
    [ Local_get result; I64_const (Vocabulary.value_bits (Vocabulary.largest integer)); I64_gt_u; overflow ]
  in
  let body =
    match (integer, operator) with
    | Vocabulary.I64, Vocabulary.Add -> computed I64_add @ signed_wrap add_overflow
    | Vocabulary.I64, Vocabulary.Subtract -> computed I64_sub @ signed_wrap subtract_overflow
    | Vocabulary.I64, Vocabulary.Multiply ->
        computed I64_mul
        @ minus_one
        @ [ If_i32
              ( [ Local_get a; I64_const Int64.min_int; I64_eq ],
                [ Local_get b; I64_eqz;
                  If_i32 ([ I32_const 0l ], [ Local_get result; Local_get b; I64_div_s; Local_get a; I64_ne ]) ] );
            overflow ]
    | Vocabulary.I64, Vocabulary.Divide ->
        nonzero
        @ minus_one
        @ [ Local_get a; I64_const Int64.min_int; I64_eq; I32_and; overflow ]
        @ minus_one
        @ [ If_i64 ([ I64_const 0L; Local_get a; I64_sub ], [ Local_get a; Local_get b; I64_div_s ]); Local_set result ]
    | (Vocabulary.I64 | Vocabulary.I32), Vocabulary.Remainder ->
        nonzero @ minus_one @ [ If_i64 ([ I64_const 0L ], [ Local_get a; Local_get b; I64_rem_s ]); Local_set result ]
    | Vocabulary.I32, Vocabulary.Divide ->
        nonzero
        @ minus_one
        @ [ If_i64 ([ I64_const 0L; Local_get a; I64_sub ], [ Local_get a; Local_get b; I64_div_s ]); Local_set result ]
        @ narrow
    | Vocabulary.I32, Vocabulary.Add -> computed I64_add @ narrow
    | Vocabulary.I32, Vocabulary.Subtract -> computed I64_sub @ narrow
    | Vocabulary.I32, Vocabulary.Multiply -> computed I64_mul @ narrow
    | Vocabulary.U64, Vocabulary.Add -> computed I64_add @ [ Local_get result; Local_get a; I64_lt_u; overflow ]
    | Vocabulary.U64, Vocabulary.Subtract -> computed I64_sub @ [ Local_get a; Local_get b; I64_lt_u; overflow ]
    | Vocabulary.U64, Vocabulary.Multiply -> computed I64_mul @ divides_back I64_div_u
    | (Vocabulary.U8 | Vocabulary.U32), Vocabulary.Add -> computed I64_add @ unsigned_narrow
    | (Vocabulary.U8 | Vocabulary.U32), Vocabulary.Subtract -> computed I64_sub @ unsigned_narrow
    | (Vocabulary.U8 | Vocabulary.U32), Vocabulary.Multiply -> computed I64_mul @ unsigned_narrow
    | (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.U64), Vocabulary.Divide -> nonzero @ computed I64_div_u
    | (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.U64), Vocabulary.Remainder -> nonzero @ computed I64_rem_u
  in
  [ Local_set b; Local_set a ] @ body @ [ Local_get result ]

let slot local = Check.Frame_slot.index (Check.Local.frame_slot local)
let array_slot local = Check.Frame_slot.index (Check.Array_local.frame_slot local)

let reference = function
  | Check.Local_held local -> [ Local_get (array_slot local) ]
  | Check.Global_held global -> [ Array_reference (Check.Array_global.index global) ]

let address held = reference held @ [ I32_wrap_i64 ]
let length_at = 0
let capacity_at = 8
let elements_at = 16
let header_bytes = 24
let page_bytes = 65536L

let reserved length = max 1 length
let width = function Vocabulary.U8 -> One | Vocabulary.U32 | Vocabulary.I32 -> Four | Vocabulary.U64 | Vocabulary.I64 -> Eight
let widths = Vocabulary.listed (function One -> Some Four | Four -> Some Eight | Eight -> None) One
let width_bytes = function One -> 1 | Four -> 4 | Eight -> 8

let loaded : type k. k Check.held -> int -> instr =
 fun held offset ->
  match Check.held_scalar held with
  | Vocabulary.Integer_scalar Vocabulary.U8 -> I64_load8_u offset
  | Vocabulary.Integer_scalar Vocabulary.U32 -> I64_load32_u offset
  | Vocabulary.Integer_scalar Vocabulary.I32 -> I64_load32_s offset
  | Vocabulary.Integer_scalar (Vocabulary.U64 | Vocabulary.I64) | Vocabulary.F64_scalar -> I64_load offset

let copied w offset = match w with One -> I64_load8_u offset | Four -> I64_load32_u offset | Eight -> I64_load offset
let stored w offset = match w with One -> I64_store8 offset | Four -> I64_store32 offset | Eight -> I64_store offset
let scalar_width : type k. k Vocabulary.scalar -> width = function
  | Vocabulary.Integer_scalar integer -> width integer
  | Vocabulary.F64_scalar -> Eight

let held_width held = scalar_width (Check.held_scalar held)

let hoisted h held = List.find_map (fun (found, pointer) -> if Check.same_array found (Check.Some_held held) then Some pointer else None) h

let element h held index =
  let elements =
    match hoisted h held with
    | Some pointer -> Hoisted pointer
    | None -> Behind (Array_header (Check.Some_held held))
  in
  [ Element_address { elements; index; width = held_width held } ]

let within held index =
  [ Local_get index ] @ address held @ [ I64_load length_at; I64_ge_u; Trap_if Vocabulary.Index_out_of_bounds ]

let rec operand : type k. (Check.some_held * int) list -> int -> k Check.operand -> instr list =
 fun h a -> function
  | Check.Constant value -> [ I64_const (Vocabulary.value_bits value) ]
  | Check.F64_constant f -> [ I64_const (Vocabulary.F64.bits f) ]
  | Check.To_f64 argument -> (
      expr h a argument
      @
      match Check.expr_scalar argument with
      | Vocabulary.Integer_scalar Vocabulary.U64 -> [ F64_convert_i64_u; I64_reinterpret_f64 ]
      | Vocabulary.Integer_scalar (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.I64) -> [ F64_convert_i64_s; I64_reinterpret_f64 ])
  | Check.Widened { argument; wider = _ } -> expr h a argument
  | Check.Negate negated -> (
      match Check.arithmetic_scalar negated with
      | Vocabulary.Integer_scalar integer -> [ I64_const 0L ] @ arithmetic h a negated @ binary a integer Vocabulary.Subtract
      | Vocabulary.F64_scalar -> arithmetic h a negated @ [ I64_const Int64.min_int; I64_xor ])
  | Check.Rounded_to_i64 { argument; rounding } ->
      let f64 bits = [ I64_const bits; F64_reinterpret_i64 ] in
      let rounded = [ Local_get a; F64_reinterpret_i64 ] in
      let round = match rounding with Vocabulary.Ties_to_even -> [ F64_reinterpret_i64; F64_nearest; I64_reinterpret_f64 ] | Vocabulary.Toward_zero -> [] in
      expr h a argument @ round @ [ Local_set a ]
      @ rounded @ f64 0xC3E0000000000000L @ [ F64_ge ]
      @ rounded @ f64 0x43E0000000000000L @ [ F64_lt; I32_and; I32_eqz; Trap_if Vocabulary.No_i64 ]
      @ rounded @ [ I64_trunc_f64_s ]
  | Check.Sqrt argument -> expr h a argument @ [ F64_reinterpret_i64; F64_sqrt; I64_reinterpret_f64 ]
  | Check.Read local -> [ Local_get (slot local) ]
  | Check.Read_global global -> [ Global_get (Global (Check.Global.index global)) ]
  | Check.Call { func; arguments } -> List.concat_map (argument h a) arguments @ [ Call (Kava (Check.Func.index func)) ]
  | Check.Index { held; index } -> arithmetic h a index @ [ Local_set a ] @ within held a @ element h held a @ [ loaded held 0 ]
  | Check.Index_proved proof ->
      let held = Check.Proof.held proof in
      element h held (slot (Check.Proof.counter proof)) @ [ loaded held 0 ]
  | Check.Length held -> address held @ [ I64_load length_at ]
  | Check.Chosen { condition; chosen; otherwise } -> expr h a (Check.Choose { condition; chosen; otherwise })

and argument h a = function
  | Check.Scalar_argument { parameter = _; value } -> expr h a value
  | Check.Array_argument { parameter = _; array } -> array_expr h a array

and array_expr : type k. (Check.some_held * int) list -> int -> k Check.array_expr -> instr list =
 fun h a -> function
  | Check.Held held -> reference held
  | Check.Choose_held { condition; chosen; otherwise } ->
      comparison h a condition @ [ If_i64 (array_expr h a chosen, array_expr h a otherwise) ]

and arithmetic : type k. (Check.some_held * int) list -> int -> k Check.arithmetic -> instr list =
 fun h a -> function
  | Check.Operand o -> operand h a o
  | Check.Binary (operator, left, right) -> (
      let left_code = arithmetic h a left and right_code = arithmetic h a right in
      match Check.arithmetic_scalar left with
      | Vocabulary.Integer_scalar integer -> left_code @ right_code @ binary a integer operator
      | Vocabulary.F64_scalar ->
          left_code @ [ F64_reinterpret_i64 ] @ right_code @ [ F64_reinterpret_i64; f64_operation (operator : Vocabulary.f64_valued Vocabulary.operator); I64_reinterpret_f64 ])

and expr : type k. (Check.some_held * int) list -> int -> k Check.expr -> instr list =
 fun h a -> function
  | Check.Arithmetic s -> arithmetic h a s
  | Check.Choose { condition; chosen; otherwise } -> (
      match (Check.as_constant chosen, Check.as_constant otherwise) with
      | Some chosen, Some otherwise ->
          [ I64_const chosen; I64_const otherwise ] @ comparison h a condition @ [ Select ]
      | None, (Some _ | None) | Some _, None -> comparison h a condition @ [ If_i64 (expr h a chosen, expr h a otherwise) ])

and comparison h a = function
  | Check.Compare (relation, left, right) ->
      compared (Check.arithmetic_scalar left) relation (arithmetic h a left) (arithmetic h a right)

and compared : type k. k Vocabulary.scalar -> Vocabulary.relation -> instr list -> instr list -> instr list =
 fun scalar relation left right ->
  match scalar with
  | Vocabulary.Integer_scalar integer -> left @ right @ [ test integer relation ]
  | Vocabulary.F64_scalar -> left @ [ F64_reinterpret_i64 ] @ right @ [ F64_reinterpret_i64; f64_test relation ]

and f64_operation (operator : Vocabulary.f64_valued Vocabulary.operator) =
  match operator with Vocabulary.Add -> F64_add | Vocabulary.Subtract -> F64_sub | Vocabulary.Multiply -> F64_mul | Vocabulary.Divide -> F64_div

and f64_test = function
  | Vocabulary.Less -> F64_lt
  | Vocabulary.Less_equal -> F64_le
  | Vocabulary.Greater -> F64_gt
  | Vocabulary.Greater_equal -> F64_ge
  | Vocabulary.Equal -> F64_eq
  | Vocabulary.Not_equal -> F64_ne

and test integer relation =
  match (Vocabulary.signedness integer, relation) with
  | (Vocabulary.Signed | Vocabulary.Unsigned), Vocabulary.Equal -> I64_eq
  | (Vocabulary.Signed | Vocabulary.Unsigned), Vocabulary.Not_equal -> I64_ne
  | Vocabulary.Signed, Vocabulary.Less -> I64_lt_s
  | Vocabulary.Unsigned, Vocabulary.Less -> I64_lt_u
  | Vocabulary.Signed, Vocabulary.Less_equal -> I64_le_s
  | Vocabulary.Unsigned, Vocabulary.Less_equal -> I64_le_u
  | Vocabulary.Signed, Vocabulary.Greater -> I64_gt_s
  | Vocabulary.Unsigned, Vocabulary.Greater -> I64_gt_u
  | Vocabulary.Signed, Vocabulary.Greater_equal -> I64_ge_s
  | Vocabulary.Unsigned, Vocabulary.Greater_equal -> I64_ge_u

let store h a local value = expr h a value @ [ Local_set (slot local) ]
let initialized h a (Check.Store { local; init }) = store h a local init

let printer : type k. k Vocabulary.scalar -> channel -> routine =
 fun scalar channel ->
  match scalar with
  | Vocabulary.Integer_scalar integer -> Digits (Vocabulary.signedness integer, channel)
  | Vocabulary.F64_scalar -> Print_f64 channel

let stream_fd = function Stdout -> 1l | Stderr -> 2l
let stream_of = function Out _ -> Stdout | Diagnostic -> Stderr

let write stream =
  [ I32_const (stream_fd stream); I32_const iovec; I32_const 1l; I32_const written; Call (Host Fd_write); Drop ]

let write_text messages stream text =
  [ I32_const iovec; I32_const (message_offset messages text); I32_store 0;
    I32_const iovec; I32_const (Int32.of_int (String.length text)); I32_store 4 ]
  @ write stream

let rec step returning messages h a = function
  | Check.If { condition; chosen; otherwise } ->
      comparison h a condition
      @ [ If (List.concat_map (statement returning messages h a) chosen, List.concat_map (statement returning messages h a) otherwise) ]
  | Check.Run { func; arguments } -> List.concat_map (argument h a) arguments @ [ Call (Kava (Check.Func.index func)) ]
  | Check.Return r -> returning h a r
  | Check.Loop found -> loop returning messages h a found
  | Check.Print { ending; value } -> expr h a value @ [ Call (Own (printer (Check.expr_scalar value) (Out ending))) ]
  | Check.Draw_line { x1; y1; x2; y2 } ->
      let shown ending = [ Call (Own (Print_f64 (Out ending))) ] in
      let next local = write_text messages Stdout Vocabulary.line_between @ [ Local_get local ] @ shown Vocabulary.Same_line in
      expr h a x1 @ expr h a y1 @ expr h a x2 @ expr h a y2
      @ [ Local_set (a + 2); Local_set (a + 1); Local_set a ]
      @ write_text messages Stdout Vocabulary.line_start
      @ shown Vocabulary.Same_line
      @ next a
      @ next (a + 1)
      @ write_text messages Stdout Vocabulary.line_between
      @ [ Local_get (a + 2) ]
      @ shown Vocabulary.Newline
  | Check.Assign { local; value } -> store h a local value
  | Check.Assign_index { held; index; value } ->
      arithmetic h a index @ expr h a value
      @ [ Local_set (a + 1); Local_set a ]
      @ within held a @ element h held a
      @ [ Local_get (a + 1); stored (held_width held) 0 ]
  | Check.Assign_proved { proof; value } ->
      let held = Check.Proof.held proof in
      expr h a value
      @ [ Local_set (a + 1) ]
      @ element h held (slot (Check.Proof.counter proof))
      @ [ Local_get (a + 1); stored (held_width held) 0 ]
  | Check.Push { held; value } -> expr h a value @ reference held @ [ Call (Own (Array_push (held_width held))) ]
  | Check.Expect { at; relation; actual; expected } ->
      let scalar = Check.arithmetic_scalar actual in
      let shown local = [ Local_get local; Call (Own (printer scalar Diagnostic)) ] in
      let piece = function
        | Vocabulary.Text text -> write_text messages Stderr text
        | Vocabulary.Got -> shown a
        | Vocabulary.Expected -> shown (a + 1)
      in
      arithmetic h a actual @ arithmetic h a expected
      @ [ Local_set (a + 1); Local_set a ]
      @ compared scalar relation [ Local_get a ] [ Local_get (a + 1) ]
      @ [ I32_eqz;
          when_true
            (List.concat_map piece (Vocabulary.expect_message at relation)
            @ [ I32_const (Int32.of_int Vocabulary.failure_status); Call (Host Proc_exit) ]) ]

and looped returning messages h a = function
  | Check.Bind_each found -> initialized h a found
  | Check.Each s -> step returning messages h a s

and loop returning messages enclosing a = function
  | Check.While { condition; body } ->
      [ Loop (comparison enclosing a condition @ [ when_true (List.concat_map (looped returning messages enclosing a) body @ [ Br 1 ]) ]) ]
  | Check.Range { counter = counter_local; limit = limit_local; lo; hi; body; lengths; guard } ->
      let { Check.set_counter; set_limit; condition; body = _ } = Check.range_loop ~counter:counter_local ~limit:limit_local ~lo ~hi body in
      let counter = slot counter_local in
      let hoisting, h =
        match lengths with
        | Check.Lengths_of_its_body Check.Some_length_may_change -> ([], [])
        | Check.Lengths_of_its_body (Check.Every_length_fixed indexed)
          when List.for_all (fun held -> List.exists (fun (found, _) -> Check.same_array found held) enclosing) indexed ->
            ([], enclosing)
        | Check.Lengths_of_its_body (Check.Every_length_fixed indexed) ->
            let h = List.mapi (fun k held -> (held, a + List.length scratch + k)) indexed in
            (h, h)
        | Check.Lengths_fixed_outside -> ([], enclosing)
      in
      let lowered body =
        [ Loop
            (comparison h a condition
            @ [ when_true
                  (List.concat_map (looped returning messages h a) body
                  @ [ Local_get counter; I64_const 1L; I64_add; Local_set counter; Br 1 ]) ]) ]
      in
      initialized enclosing a set_counter
      @ initialized enclosing a set_limit
      @ List.concat_map (fun (held, pointer) -> [ Elements_pointer (Array_header held); Local_set pointer ]) hoisting
      @ (match guard with
        | Check.Unguarded -> lowered body
        | Check.Guarded_by guard ->
            let holds, fast = Check.guarded_loop ~limit:limit_local guard body in
            comparison [] a holds @ [ If (lowered fast, lowered body) ])

and statement returning messages h a = function
  | Check.Bind found -> initialized h a found
  | Check.Step s -> step returning messages h a s

let pointer_locals most = List.init most (fun _ -> I32)

let leave = [ Global_get Depth; I32_const 1l; I32_sub; Global_set Depth ]
let returned h a value = expr h a value @ leave @ [ Return ]
let left _ _ () = leave @ [ Return ]
let never _ _ n = Vocabulary.never n

let digits (signedness, channel) =
  let value = 0 in
  let at = 1 in
  let negative = 2 in
  let remainder = 3 in
  let finish =
    match channel with
    | Out Vocabulary.Newline -> [ I32_const (Int32.pred digits_end); Local_tee at; I32_const 10l; I32_store8 ]
    | Out Vocabulary.Same_line | Diagnostic -> [ I32_const digits_end; Local_set at ]
  in
  let digit, step_down, sign, setup =
    match signedness with
    | Vocabulary.Signed ->
        ( [ Local_get value; I64_const 10L; I64_rem_s; Local_set remainder;
            I64_const 0L; Local_get remainder; I64_sub; Local_get remainder; Local_get negative; Select ],
          I64_div_s,
          [ Local_get negative; when_true [ Local_get at; I32_const 1l; I32_sub; Local_tee at; I32_const 45l; I32_store8 ] ],
          [ Local_get value; I64_const 0L; I64_lt_s; Local_set negative ] )
    | Vocabulary.Unsigned -> ([ Local_get value; I64_const 10L; I64_rem_u ], I64_div_u, [], [])
  in
  let locals = match signedness with Vocabulary.Signed -> [ I32; I32; I64 ] | Vocabulary.Unsigned -> [ I32 ] in
  {
    locals;
    code =
      setup
      @ finish
      @ [ Loop
            ([ Local_get at; I32_const 1l; I32_sub; Local_tee at ]
            @ digit
            @ [ I64_const 48L; I64_add; I32_wrap_i64; I32_store8;
                Local_get value; I64_const 10L; step_down; Local_tee value;
                I64_const 0L; I64_ne; Br_if 0 ]) ]
      @ sign
      @ [ I32_const iovec; Local_get at; I32_store 0;
          I32_const iovec; I32_const digits_end; Local_get at; I32_sub; I32_store 4 ]
      @ write (stream_of channel);
  }

let limb_bytes_of_any_f64 = 720
let digit_bytes_of_any_f64 = 832
let text_bytes_of_any_f64 = 48
let scratch_bytes_of_any_f64 = limb_bytes_of_any_f64 + digit_bytes_of_any_f64 + text_bytes_of_any_f64
let f64_text_at = [ Print_scratch; I32_const (Int32.of_int (limb_bytes_of_any_f64 + digit_bytes_of_any_f64)); I32_add ]

let f64_text =
  let x = 0 and mantissa = 1 and count = 2 and shift = 3 and factor = 4 and n = 5 and i = 6 and carry = 7 in
  let v = 8 and p = 9 and q = 10 and stop = 11 and t = 12 and exponent = 13 and limb = 14 and up = 15 in
  let billion = 1_000_000_000L in
  let exponent_mask = 0x7FF0000000000000L and fraction_mask = 0xFFFFFFFFFFFFFL in
  let digits_at = [ Print_scratch; I32_const (Int32.of_int limb_bytes_of_any_f64); I32_add ] in
  let limb_at index = [ Print_scratch; Local_get index; I32_const 8l; I32_mul; I32_add ] in
  let byte_at local offset = [ Local_get local; I32_const (Int32.of_int offset); I32_add; I32_load8_u ] in
  let bump local by = [ Local_get local; I32_const by; I32_add; Local_set local ] in
  let put_value value = [ Local_get t ] @ value @ [ I32_store8 ] @ bump t 1l in
  let put c = put_value [ I32_const (Int32.of_int (Char.code c)) ] in
  let put_text text = List.concat_map put (List.init (String.length text) (String.get text)) in
  let put_digit value = put_value (value @ [ I32_const 48l; I32_add ]) in
  let counted local body = [ Block [ Loop ([ Local_get local; I32_eqz; Br_if 1 ] @ body @ [ Br 0 ]) ] ] in
  let scale =
    counted count
      ([ I64_const 0L; Local_set carry; I32_const 0l; Local_set i ]
      @ [ Block
            [ Loop
                ([ Local_get i; Local_get n; I32_ge_u; Br_if 1 ]
                @ limb_at i @ [ I64_load 0; Local_get factor; I64_mul; Local_get carry; I64_add; Local_set v ]
                @ limb_at i @ [ Local_get v; I64_const billion; I64_rem_u; I64_store 0 ]
                @ [ Local_get v; I64_const billion; I64_div_u; Local_set carry ]
                @ bump i 1l @ [ Br 0 ]) ] ]
      @ [ Local_get carry; I64_const 0L; I64_ne; when_true (limb_at n @ [ Local_get carry; I64_store 0 ] @ bump n 1l) ]
      @ bump count (-1l))
  in
  let write_limbs =
    [ Local_get n; Local_set i ]
    @ counted i
        (bump i (-1l)
        @ limb_at i @ [ I64_load 0; Local_set limb ]
        @ [ Local_get q; I32_const 9l; I32_add; Local_set stop ]
        @ [ Block
              [ Loop
                  ([ Local_get stop; Local_get q; I32_eq; Br_if 1 ]
                  @ bump stop (-1l)
                  @ [ Local_get stop; Local_get limb; I64_const 10L; I64_rem_u; I32_wrap_i64; I32_const 48l; I32_add; I32_store8 ]
                  @ [ Local_get limb; I64_const 10L; I64_div_u; Local_set limb; Br 0 ]) ] ]
        @ bump q 9l)
    @ [ Local_get q; Local_set stop; I32_const 20l; Local_set i ]
    @ counted i ([ Local_get q; I32_const 48l; I32_store8 ] @ bump q 1l @ bump i (-1l))
  in
  let first_digit =
    digits_at @ [ I32_const 1l; I32_add; Local_set p ]
    @ [ Block [ Loop (byte_at p 0 @ [ I32_const 48l; I32_ne; Br_if 1 ] @ bump p 1l @ [ Br 0 ]) ] ]
  in
  let rounded =
    byte_at p 17 @ [ I32_const 53l; I32_gt_u; Local_set up ]
    @ byte_at p 17
    @ [ I32_const 53l; I32_eq;
        when_true
          (byte_at p 16 @ [ I32_const 1l; I32_and; Local_set up ]
          @ [ Local_get p; I32_const 18l; I32_add; Local_set q ]
          @ [ Block
                [ Loop
                    ([ Local_get q; Local_get stop; I32_ge_u; Br_if 1 ]
                    @ byte_at q 0 @ [ I32_const 48l; I32_ne; when_true [ I32_const 1l; Local_set up ] ]
                    @ bump q 1l @ [ Br 0 ]) ] ]) ]
    @ [ Local_get up;
        when_true
          ([ Local_get p; I32_const 16l; I32_add; Local_set q ]
          @ [ Block
                [ Loop
                    (byte_at q 0 @ [ I32_const 57l; I32_ne; Br_if 1 ]
                    @ [ Local_get q; I32_const 48l; I32_store8 ] @ bump q (-1l) @ [ Br 0 ]) ] ]
          @ [ Local_get q ] @ byte_at q 0 @ [ I32_const 1l; I32_add; I32_store8 ]
          @ [ Local_get q; Local_get p; I32_lt_u; when_true [ Local_get q; Local_set p ] ]) ]
  in
  let shown =
    [ Local_get stop; Local_get p; I32_sub; I32_const 1l; I32_sub; Local_get shift; I32_sub; Local_set exponent ]
    @ put_value (byte_at p 0) @ put '.'
    @ [ I32_const 1l; Local_set i ]
    @ [ Block
          [ Loop
              ([ Local_get i; I32_const 17l; I32_eq; Br_if 1 ]
              @ put_value [ Local_get p; Local_get i; I32_add; I32_load8_u ]
              @ bump i 1l @ [ Br 0 ]) ] ]
    @ put 'e'
    @ [ Local_get exponent; I32_const 0l; I32_lt_s;
        If (put '-' @ [ I32_const 0l; Local_get exponent; I32_sub; Local_set exponent ], put '+') ]
    @ [ Local_get exponent; I32_const 100l; I32_ge_u;
        when_true
          (put_digit [ Local_get exponent; I32_const 100l; I32_div_u ]
          @ [ Local_get exponent; I32_const 100l; I32_rem_u; Local_set exponent ]) ]
    @ put_digit [ Local_get exponent; I32_const 10l; I32_div_u ]
    @ put_digit [ Local_get exponent; I32_const 10l; I32_rem_u ]
  in
  let finite =
    [ Local_get x; I64_const 0L; I64_lt_s; when_true (put '-') ]
    @ [ Local_get x; I64_const Int64.max_int; I64_and; Local_set x ]
    @ [ Local_get x; I64_eqz; when_true (put_text "0.0000000000000000e+00" @ [ Br 1 ]) ]
    @ [ Local_get x; I64_const 52L; I64_shr_u; I32_wrap_i64; Local_set exponent ]
    @ [ Local_get x; I64_const fraction_mask; I64_and; Local_set mantissa ]
    @ [ Local_get exponent; I32_eqz;
        If
          ( [ I32_const (-1074l); Local_set exponent ],
            [ Local_get mantissa; I64_const 0x10000000000000L; I64_or; Local_set mantissa;
              Local_get exponent; I32_const 1075l; I32_sub; Local_set exponent ] ) ]
    @ [ Local_get exponent; I32_const 0l; I32_lt_s;
        If
          ( [ I64_const 5L; Local_set factor; I32_const 0l; Local_get exponent; I32_sub; Local_tee count; Local_set shift ],
            [ I64_const 2L; Local_set factor; Local_get exponent; Local_set count; I32_const 0l; Local_set shift ] ) ]
    @ [ Print_scratch; Local_get mantissa; I64_const billion; I64_rem_u; I64_store 0 ]
    @ [ Print_scratch; Local_get mantissa; I64_const billion; I64_div_u; I64_store 8 ]
    @ [ I32_const 2l; Local_set n ]
    @ scale
    @ digits_at @ [ I32_const 48l; I32_store8 ]
    @ digits_at @ [ I32_const 1l; I32_add; Local_set q ]
    @ write_limbs @ first_digit @ rounded @ shown
  in
  {
    locals = [ I64; I32; I32; I64; I32; I32; I64; I64; I32; I32; I32; I32; I32; I64; I32 ];
    code =
      f64_text_at @ [ Local_set t ]
      @ [ Block
            ([ Local_get x; I64_const exponent_mask; I64_and; I64_const exponent_mask; I64_eq;
               when_true
                 ([ Local_get x; I64_const fraction_mask; I64_and; I64_eqz;
                    If ([ Local_get x; I64_const 0L; I64_lt_s; when_true (put '-') ] @ put_text "inf", put_text "nan") ]
                 @ [ Br 1 ]) ]
            @ finite) ]
      @ [ Local_get t ];
  }

let print_f64 channel =
  let t = 1 in
  let ending =
    match channel with
    | Out Vocabulary.Newline -> [ Local_get t; I32_const 10l; I32_store8; Local_get t; I32_const 1l; I32_add; Local_set t ]
    | Out Vocabulary.Same_line | Diagnostic -> []
  in
  {
    locals = [ I32 ];
    code =
      [ Local_get 0; Call (Own F64_text); Local_set t ]
      @ ending
      @ [ I32_const iovec ] @ f64_text_at @ [ I32_store 0; I32_const iovec; Local_get t ] @ f64_text_at @ [ I32_sub; I32_store 4 ]
      @ write (stream_of channel);
  }

let trap_routine messages trap =
  {
    locals = [];
    code =
      write_text messages Stderr (Vocabulary.trap_text trap)
      @ [ I32_const (Int32.of_int (Vocabulary.trap_status trap)); Call (Host Proc_exit) ];
  }

let push_routine w =
  let element_bytes = width_bytes w in
  let value = 0 in
  let header = 2 in
  let length = 3 in
  let capacity = 4 in
  let pages = 5 in
  let grown = 6 in
  let block = 7 in
  let k = 8 in
  let out_of_memory = [ Call (Own (Trap Vocabulary.Out_of_memory)) ] in
  let grow =
    [ Local_get capacity; I64_const (Int64.of_int (2 * element_bytes)); I64_mul;
      I64_const (Int64.pred page_bytes); I64_add; I64_const page_bytes; I64_div_u; Local_set pages;
      Local_get pages; I32_wrap_i64; Memory_grow; Local_tee grown; I32_const (-1l); I32_eq; when_true out_of_memory;
      Local_get grown; I64_extend_i32_u; I64_const page_bytes; I64_mul; Local_set block;
      Copy_elements { header; block; counter = k; length; width = w };
      Local_get header; Local_get block; I64_store elements_at;
      Local_get header; Local_get capacity; Local_get capacity; I64_add; I64_store capacity_at ]
  in
  {
    locals = [ I32; I64; I64; I64; I32; I64; I64 ];
    code =
      [ Local_get 1; I32_wrap_i64; Local_set header;
        Local_get header; I64_load length_at; Local_set length;
        Local_get header; I64_load capacity_at; Local_set capacity;
        Local_get length; Local_get capacity; I64_eq; when_true grow;
        Element_address { elements = Behind (Header_local header); index = length; width = w };
        Local_get value; stored w 0;
        Local_get header; Local_get length; I64_const 1L; I64_add; I64_store length_at ];
  }

let kava_function messages f =
  let a = Check.function_locals f in
  let arguments = List.length (Check.function_parameters f) in
  let most_indexed = Check.function_most_indexed f in
  let hoisting =
    match Check.function_body_lengths f with
    | Check.Every_length_fixed indexed -> List.mapi (fun k held -> (held, a + List.length scratch + most_indexed + k)) indexed
    | Check.Some_length_may_change -> []
  in
  let enter =
    [ Global_get Depth; I32_const 1l; I32_add; Global_set Depth;
      Global_get Depth; I32_const (Int32.of_int Vocabulary.depth_limit); I32_gt_s;
      Trap_if Vocabulary.Call_too_deep ]
    @ List.concat_map (fun (held, pointer) -> [ Elements_pointer (Array_header held); Local_set pointer ]) hoisting
  in
  let giving, code =
    match f with
    | Check.Valued { id = _; body = Check.Valued_returns_anywhere body } -> (1, enter @ List.concat_map (statement returned messages hoisting a) body)
    | Check.Void { id = _; body = Check.Void_returns_anywhere body } -> (0, enter @ List.concat_map (statement left messages hoisting a) body @ leave)
    | Check.Valued { id = _; body = Check.Valued_returns_at_end { statements = body; gives } } ->
        (1, enter @ List.concat_map (statement never messages hoisting a) body @ returned hoisting a gives)
    | Check.Void { id = _; body = Check.Void_returns_at_end body } -> (0, enter @ List.concat_map (statement never messages hoisting a) body @ leave)
  in
  { arguments; giving; body = { locals = List.init (a - arguments) (fun _ -> I64) @ scratch @ pointer_locals (most_indexed + List.length hoisting); code } }

let top messages a = function
  | Check.Set_global { global; init } -> expr [] a init @ [ Global_set (Global (Check.Global.index global)) ]
  | Check.Set_array_global { global; elements = items } ->
      let held = Check.Global_held global in
      let w = held_width held in
      let header = Array_header (Check.Some_held held) in
      let length = List.length items in
      address held @ [ I64_const (Int64.of_int length); I64_store length_at ]
      @ address held @ [ I64_const (Int64.of_int (reserved length)); I64_store capacity_at ]
      @ address held @ reference held @ [ I64_const (Int64.of_int header_bytes); I64_add; I64_store elements_at ]
      @ List.concat
          (List.mapi
             (fun k item ->
               expr [] a item
               @ [ Local_set (a + 1); I64_const (Int64.of_int k); Local_set a;
                   Element_address { elements = Behind header; index = a; width = w };
                   Local_get (a + 1); stored w 0 ])
             items)
  | Check.Statement s -> statement never messages [] a s

let lower inlined =
  let ({ Check.functions; main } as checked) = Check.Inlined.program inlined in
  let a = Check.main_locals checked in
  let messages = Check.texts checked in
  {
    main =
      {
        locals =
          List.init a (fun _ -> I64)
          @ scratch
          @ pointer_locals (Check.main_most_indexed checked);
        code = List.concat_map (top messages a) main };
    globals = Check.main_globals checked;
    arrays =
      List.map
        (function Vocabulary.Some_scalar scalar, length -> { width = scalar_width scalar; slots = reserved length })
        (Check.main_arrays checked);
    functions = List.map (fun f -> (Check.function_index f, kava_function messages f)) functions;
    digit_routines = List.map (fun c -> (c, digits c)) channels;
    trap_routines = List.map (fun t -> (t, trap_routine messages t)) Vocabulary.traps;
    push_routines = List.map (fun w -> (w, push_routine w)) widths;
    text_routine = f64_text;
    print_routines = List.map (fun c -> (c, print_f64 c)) outputs;
    messages;
  }

let rec unsigned bytes n =
  let low = n land 0x7f in
  let rest = n lsr 7 in
  if rest = 0 then Buffer.add_char bytes (Char.chr low)
  else (
    Buffer.add_char bytes (Char.chr (low lor 0x80));
    unsigned bytes rest)

let rec signed64 bytes n =
  let low = Int64.to_int (Int64.logand n 0x7fL) in
  let rest = Int64.shift_right n 7 in
  let sign_clear = low land 0x40 = 0 in
  if (Int64.equal rest 0L && sign_clear) || (Int64.equal rest (-1L) && not sign_clear) then
    Buffer.add_char bytes (Char.chr low)
  else (
    Buffer.add_char bytes (Char.chr (low lor 0x80));
    signed64 bytes rest)

type defined = Start | Routine of routine | Kava_function of int
type signature = Fd_write_type | Proc_exit_type | I64s of { taking : int; giving : int } | Text_end_type

let imports = [ Fd_write; Proc_exit ]
let global_index = function Depth -> 0 | Global k -> 1 + k

let shape = function
  | Fd_write_type -> ([ I32; I32; I32; I32 ], [ I32 ])
  | Proc_exit_type -> ([ I32 ], [])
  | I64s { taking; giving } -> (List.init taking (fun _ -> I64), List.init giving (fun _ -> I64))
  | Text_end_type -> ([ I64 ], [ I32 ])

let import_name = function Fd_write -> "fd_write" | Proc_exit -> "proc_exit"
let import_signature = function Fd_write -> Fd_write_type | Proc_exit -> Proc_exit_type

let defined_signature functions = function
  | Start | Routine (Trap _) -> I64s { taking = 0; giving = 0 }
  | Routine (Digits _ | Print_f64 _) -> I64s { taking = 1; giving = 0 }
  | Routine F64_text -> Text_end_type
  | Routine (Array_push _) -> I64s { taking = 2; giving = 0 }
  | Kava_function i ->
      let { arguments; giving; body = _ } = List.assoc i functions in
      I64s { taking = arguments; giving }

let position wanted items =
  let rec go i = function
    | [] -> failwith "wasm: an index of something the module never lists"
    | item :: rest -> if item = wanted then i else go (i + 1) rest
  in
  go 0 items


type scope = { depth : int; traps : (Vocabulary.trap * int) list }

let outside = { depth = 0; traps = [] }

let rec traps_in code =
  List.concat_map
    (function
      | Trap_if t -> [ t ]
      | If (chosen, otherwise) | If_i64 (chosen, otherwise) | If_i32 (chosen, otherwise) -> traps_in chosen @ traps_in otherwise
      | Loop body | Block body -> traps_in body
      | I32_const _ | I64_const _ | Array_reference _ | Local_get _ | Local_set _ | Local_tee _ | Global_get _ | Global_set _
      | I64_add | I64_sub | I64_mul | I64_eq | I64_eqz | I64_xor | I64_and | I64_lt_s | I64_lt_u | I64_gt_s | I64_gt_u
      | I64_le_s | I64_le_u | I64_ge_s | I64_ge_u | I64_ne | I64_rem_s | I64_div_s | I64_div_u | I64_rem_u | I32_add
      | I32_sub | I32_gt_s | I32_eq | I32_or | I32_and | I32_wrap_i64 | I32_eqz | I32_mul | I64_extend_i32_u | Memory_grow
      | I64_or | I64_shr_u | I32_ne | I32_lt_u | I32_lt_s | I32_gt_u | I32_ge_u | I32_div_u | I32_rem_u | I32_load8_u | F64_add | F64_sub | F64_mul
      | F64_div | F64_sqrt | F64_nearest | I64_trunc_f64_s | F64_eq | F64_ne | F64_lt | F64_gt | F64_le | F64_ge | F64_convert_i64_s | F64_convert_i64_u
      | F64_reinterpret_i64 | I64_reinterpret_f64 | Print_scratch
      | I32_store _ | I32_store8 | I64_load _ | I64_load8_u _ | I64_load32_s _ | I64_load32_u _ | I64_store _
      | I64_store8 _ | I64_store32 _ | Call _ | Drop | Select | Br _ | Br_if _ | Return | Unreachable
      | Elements_pointer _ | Element_address _ | Copy_elements _ ->
          [])
    code

let rec instr array_at scratch_at index scope bytes =
  let byte n = Buffer.add_char bytes (Char.chr n) in
  let block kind body =
    byte kind;
    List.iter (instr array_at scratch_at index { scope with depth = scope.depth + 1 } bytes) body
  in
  function
  | I32_const n ->
      byte 0x41;
      signed64 bytes (Int64.of_int32 n)
  | I64_const n ->
      byte 0x42;
      signed64 bytes n
  | Array_reference k ->
      byte 0x42;
      signed64 bytes (Int64.of_int (array_at k))
  | Elements_pointer header ->
      let at = match header with Array_header (Check.Some_held held) -> address held | Header_local local -> [ Local_get local ] in
      List.iter (instr array_at scratch_at index scope bytes) (at @ [ I64_load elements_at; I32_wrap_i64 ])
  | Element_address { elements; index = i; width = w } ->
      let pointer = match elements with Hoisted local -> Local_get local | Behind header -> Elements_pointer header in
      List.iter (instr array_at scratch_at index scope bytes)
        [ pointer; Local_get i; I32_wrap_i64; I32_const (Int32.of_int (width_bytes w)); I32_mul; I32_add ]
  | Copy_elements { header; block; counter; length; width = w } ->
      List.iter (instr array_at scratch_at index scope bytes)
        [ I64_const 0L; Local_set counter;
          Loop
            [ Local_get block; I32_wrap_i64; Local_get counter; I32_wrap_i64; I32_const (Int32.of_int (width_bytes w)); I32_mul;
              I32_add; Element_address { elements = Behind (Header_local header); index = counter; width = w }; copied w 0;
              stored w 0; Local_get counter; I64_const 1L; I64_add; Local_tee counter; Local_get length; I64_lt_u; Br_if 0 ] ]
  | Local_get i ->
      byte 0x20;
      unsigned bytes i
  | Local_set i ->
      byte 0x21;
      unsigned bytes i
  | Local_tee i ->
      byte 0x22;
      unsigned bytes i
  | Global_get g ->
      byte 0x23;
      unsigned bytes (global_index g)
  | Global_set g ->
      byte 0x24;
      unsigned bytes (global_index g)
  | I64_add -> byte 0x7c
  | I64_sub -> byte 0x7d
  | I64_mul -> byte 0x7e
  | I64_eq -> byte 0x51
  | I64_eqz -> byte 0x50
  | I64_xor -> byte 0x85
  | I64_and -> byte 0x83
  | I64_lt_s -> byte 0x53
  | I64_lt_u -> byte 0x54
  | I64_gt_s -> byte 0x55
  | I64_gt_u -> byte 0x56
  | I64_le_s -> byte 0x57
  | I64_le_u -> byte 0x58
  | I64_ge_s -> byte 0x59
  | I64_ge_u -> byte 0x5a
  | I64_ne -> byte 0x52
  | I64_rem_s -> byte 0x81
  | I64_div_s -> byte 0x7f
  | I64_div_u -> byte 0x80
  | I64_rem_u -> byte 0x82
  | I32_add -> byte 0x6a
  | I32_sub -> byte 0x6b
  | I32_gt_s -> byte 0x4a
  | I32_eq -> byte 0x46
  | I32_or -> byte 0x72
  | I32_and -> byte 0x71
  | I32_wrap_i64 -> byte 0xa7
  | I32_eqz -> byte 0x45
  | I32_mul -> byte 0x6c
  | I64_extend_i32_u -> byte 0xad
  | I64_or -> byte 0x84
  | I64_shr_u -> byte 0x88
  | I32_ne -> byte 0x47
  | I32_lt_u -> byte 0x49
  | I32_lt_s -> byte 0x48
  | I32_gt_u -> byte 0x4b
  | I32_ge_u -> byte 0x4f
  | I32_div_u -> byte 0x6e
  | I32_rem_u -> byte 0x70
  | I32_load8_u ->
      byte 0x2d;
      unsigned bytes 0;
      unsigned bytes 0
  | F64_add -> byte 0xa0
  | F64_sub -> byte 0xa1
  | F64_mul -> byte 0xa2
  | F64_div -> byte 0xa3
  | F64_sqrt -> byte 0x9f
  | F64_nearest -> byte 0x9e
  | I64_trunc_f64_s -> byte 0xb0
  | F64_eq -> byte 0x61
  | F64_ne -> byte 0x62
  | F64_lt -> byte 0x63
  | F64_gt -> byte 0x64
  | F64_le -> byte 0x65
  | F64_ge -> byte 0x66
  | F64_convert_i64_s -> byte 0xb9
  | F64_convert_i64_u -> byte 0xba
  | I64_reinterpret_f64 -> byte 0xbd
  | F64_reinterpret_i64 -> byte 0xbf
  | Print_scratch ->
      byte 0x41;
      signed64 bytes (Int64.of_int scratch_at)
  | Memory_grow ->
      byte 0x40;
      byte 0x00
  | I64_load offset ->
      byte 0x29;
      unsigned bytes 3;
      unsigned bytes offset
  | I64_load8_u offset ->
      byte 0x31;
      unsigned bytes 0;
      unsigned bytes offset
  | I64_load32_s offset ->
      byte 0x34;
      unsigned bytes 2;
      unsigned bytes offset
  | I64_load32_u offset ->
      byte 0x35;
      unsigned bytes 2;
      unsigned bytes offset
  | I64_store offset ->
      byte 0x37;
      unsigned bytes 3;
      unsigned bytes offset
  | I64_store8 offset ->
      byte 0x3c;
      unsigned bytes 0;
      unsigned bytes offset
  | I64_store32 offset ->
      byte 0x3e;
      unsigned bytes 2;
      unsigned bytes offset
  | I32_store offset ->
      byte 0x36;
      unsigned bytes 2;
      unsigned bytes offset
  | I32_store8 ->
      byte 0x3a;
      unsigned bytes 0;
      unsigned bytes 0
  | Call f ->
      byte 0x10;
      unsigned bytes (index f)
  | Drop -> byte 0x1a
  | Select -> byte 0x1b
  | If (chosen, otherwise) -> (
      byte 0x04;
      block 0x40 chosen;
      (match otherwise with [] -> () | _ :: _ -> block 0x05 otherwise);
      byte 0x0b)
  | If_i64 (chosen, otherwise) ->
      byte 0x04;
      block 0x7e chosen;
      block 0x05 otherwise;
      byte 0x0b
  | If_i32 (chosen, otherwise) ->
      byte 0x04;
      block 0x7f chosen;
      block 0x05 otherwise;
      byte 0x0b
  | Loop body ->
      byte 0x03;
      block 0x40 body;
      byte 0x0b
  | Block body ->
      byte 0x02;
      block 0x40 body;
      byte 0x0b
  | Br depth ->
      byte 0x0c;
      unsigned bytes depth
  | Br_if depth ->
      byte 0x0d;
      unsigned bytes depth
  | Return -> byte 0x0f
  | Unreachable -> byte 0x00
  | Trap_if t -> (
      match List.assoc_opt t scope.traps with
      | Some level ->
          byte 0x0d;
          unsigned bytes (scope.depth - level - 1)
      | None -> failwith "wasm: a trap its function's blocks never opened")

let valtype = function I32 -> '\x7f' | I64 -> '\x7e'

let vector bytes items add =
  unsigned bytes (List.length items);
  List.iter (add bytes) items

let name bytes text =
  unsigned bytes (String.length text);
  Buffer.add_string bytes text

let section out id fill =
  let content = Buffer.create 64 in
  fill content;
  Buffer.add_char out (Char.chr id);
  unsigned out (Buffer.length content);
  Buffer.add_buffer out content

let functype bytes (params, results) =
  Buffer.add_char bytes '\x60';
  vector bytes params (fun b t -> Buffer.add_char b (valtype t));
  vector bytes results (fun b t -> Buffer.add_char b (valtype t))

let with_trap_blocks array_at scratch_at index bytes results code =
  match List.filter (fun t -> List.mem t (traps_in code)) Vocabulary.traps with
  | [] -> List.iter (instr array_at scratch_at index outside bytes) code
  | used ->
      let k = List.length used in
      for _ = 0 to k do
        Buffer.add_string bytes "\x02\x40"
      done;
      let inner = { depth = k + 1; traps = List.mapi (fun i t -> (t, k - i)) used } in
      List.iter (instr array_at scratch_at index inner bytes) code;
      instr array_at scratch_at index outside bytes (Br k);
      List.iter
        (fun t ->
          Buffer.add_char bytes '\x0b';
          instr array_at scratch_at index outside bytes (Call (Own (Trap t)));
          instr array_at scratch_at index outside bytes Unreachable)
        used;
      Buffer.add_char bytes '\x0b';
      (match results with [] -> () | _ :: _ -> instr array_at scratch_at index outside bytes Unreachable)

let function_body array_at scratch_at index bytes (results, { locals; code }) =
  let content = Buffer.create 64 in
  vector content locals (fun b t ->
      unsigned b 1;
      Buffer.add_char b (valtype t));
  with_trap_blocks array_at scratch_at index content results code;
  Buffer.add_char content '\x0b';
  unsigned bytes (Buffer.length content);
  Buffer.add_buffer bytes content

let array_places messages arrays =
  let messages_end = Int32.to_int message_at + String.length (String.concat "" messages) in
  let first = (messages_end + 7) / 8 * 8 in
  let places, data_end =
    List.fold_left
      (fun (places, at) { width = w; slots } -> (at :: places, (at + header_bytes + (width_bytes w * slots) + 7) / 8 * 8))
      ([], first) arrays
  in
  (data_end, List.rev places)

let encode { main; globals; arrays; functions; digit_routines; trap_routines; push_routines; text_routine; print_routines; messages } =
  let data_end, places = array_places messages arrays in
  let array_at k = List.nth places k in
  let scratch_at = data_end in
  let memory_end = scratch_at + scratch_bytes_of_any_f64 in
  let defined =
    [ Start ]
    @ List.map (fun (c, _) -> Routine (Digits c)) digit_routines
    @ List.map (fun (t, _) -> Routine (Trap t)) trap_routines
    @ List.map (fun (w, _) -> Routine (Array_push w)) push_routines
    @ List.map (fun (i, _) -> Kava_function i) functions
    @ [ Routine F64_text ]
    @ List.map (fun (c, _) -> Routine (Print_f64 c)) print_routines
  in
  let defined_index d = List.length imports + position d defined in
  let index = function
    | Host i -> position i imports
    | Own r -> defined_index (Routine r)
    | Kava i -> defined_index (Kava_function i)
  in
  let body = function
    | Start -> main
    | Routine (Digits c) -> List.assoc c digit_routines
    | Routine (Trap t) -> List.assoc t trap_routines
    | Routine (Array_push w) -> List.assoc w push_routines
    | Routine F64_text -> text_routine
    | Routine (Print_f64 c) -> List.assoc c print_routines
    | Kava_function i -> (List.assoc i functions).body
  in
  let signatures =
    List.sort_uniq compare
      ([ Fd_write_type; Proc_exit_type ] @ List.map (defined_signature functions) defined)
  in
  let type_index s = position s signatures in
  let out = Buffer.create 256 in
  Buffer.add_string out "\x00asm\x01\x00\x00\x00";
  section out 1 (fun b -> vector b (List.map shape signatures) functype);
  section out 2 (fun b ->
      vector b imports (fun b i ->
          name b "wasi_snapshot_preview1";
          name b (import_name i);
          Buffer.add_char b '\x00';
          unsigned b (type_index (import_signature i))));
  section out 3 (fun b ->
      vector b defined (fun b d -> unsigned b (type_index (defined_signature functions d))));
  section out 5 (fun b ->
      unsigned b 1;
      Buffer.add_char b '\x00';
      unsigned b ((memory_end + 65535) / 65536));
  section out 6 (fun b ->
      vector b (Depth :: List.init globals (fun k -> Global k)) (fun b g ->
          let kind, zero = match g with Depth -> (I32, I32_const 0l) | Global _ -> (I64, I64_const 0L) in
          Buffer.add_char b (valtype kind);
          Buffer.add_char b '\x01';
          instr array_at scratch_at index outside b zero;
          Buffer.add_char b '\x0b'));
  section out 7 (fun b ->
      vector b [ ("_start", '\x00', defined_index Start); ("memory", '\x02', 0) ] (fun b (field, kind, i) ->
          name b field;
          Buffer.add_char b kind;
          unsigned b i));
  section out 10 (fun b ->
      vector b (List.map (fun d -> (snd (shape (defined_signature functions d)), body d)) defined) (function_body array_at scratch_at index));
  section out 11 (fun b ->
      unsigned b 1;
      Buffer.add_char b '\x00';
      instr array_at scratch_at index outside b (I32_const message_at);
      Buffer.add_char b '\x0b';
      name b (String.concat "" messages));
  Buffer.contents out

let run inlined = encode (lower inlined)
