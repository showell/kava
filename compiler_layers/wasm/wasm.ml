type valtype = I32 | I64
type import = Fd_write | Proc_exit
type channel = Out of Vocabulary.ending | Diagnostic
type stream = Stdout | Stderr
type width = One | Four | Eight
type room = { width : width; slots : int }
type routine = Digits of (Vocabulary.signedness * channel) | Trap of Vocabulary.trap | Array_push of width | F64_text | Print_f64 of channel
type func = Host of import | Own of routine | Kava of int
type global = Depth | Heap_used | Global of int

type read = Local of int | Bits of Int64.t | Array_at of int
type elements_at = Elements_local of int | Behind_header_local of int | Inline_elements of int

type instr =
  | I32_const of Int32.t
  | I64_const of Int64.t
  | Array_reference of int
  | Message_address of string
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
  | Element_address of { elements : elements_at; index : read; width : width }
  | Copy_elements of { header : int; block : int; counter : int; length : int; width : width }

type ending = Falls_off | Gives
type body = { locals : valtype list; code : instr list; ending : ending }

type kava_function = { arguments : int; body : body }

let when_true body = If (body, [])

type wasm_module = {
  main : body;
  globals : int;
  arrays : (int * room) list;
  functions : (int * kava_function) list;
  digit_routines : ((Vocabulary.signedness * channel) * body) list;
  trap_routines : (Vocabulary.trap * body) list;
  push_routines : (width * body) list;
  text_routine : body;
  print_routines : (channel * body) list;
}

let iovec = 0l
let written = 8l
let message_at = 48l
let digits_end = message_at

let message_offset messages wanted =
  let rec go at = function
    | [] -> failwith "wasm: a text the module's messages never list"
    | text :: rest -> if String.equal text wanted then at else go (Int32.add at (Int32.of_int (String.length text))) rest
  in
  go message_at messages

let outputs =
  Vocabulary.listed (function Out Vocabulary.Newline -> Some (Out Vocabulary.Same_line) | Out Vocabulary.Same_line -> Some Diagnostic | Diagnostic -> None) (Out Vocabulary.Newline)

let channels = List.concat_map (fun channel -> List.map (fun signedness -> (signedness, channel)) Vocabulary.signednesses) outputs


let binary integer (operator : Vocabulary.integer_valued Vocabulary.operator) ~a ~b ~result =
  let overflow = Trap_if (Vocabulary.Overflow integer) in
  let minus_one = [ b; I64_const (-1L); I64_eq ] in
  let nonzero = [ b; I64_eqz; Trap_if Vocabulary.Division_by_zero ] in
  let computed op = [ a; b; op; Local_set result ] in
  let add_overflow = [ a; Local_get result; I64_xor; b; Local_get result; I64_xor ] in
  let subtract_overflow = [ a; b; I64_xor; a; Local_get result; I64_xor ] in
  let signed_wrap sign = sign @ [ I64_and; I64_const 0L; I64_lt_s; overflow ] in
  let divides_back divide = [ b; I64_eqz; If_i32 ([ I32_const 0l ], [ Local_get result; b; divide; a; I64_ne ]); overflow ] in
  let narrow =
    [ Local_get result; I64_const (Vocabulary.value_bits (Vocabulary.least integer)); I64_lt_s;
      Local_get result; I64_const (Vocabulary.value_bits (Vocabulary.largest integer)); I64_gt_s; I32_or; overflow ]
  in
  let unsigned_narrow = [ Local_get result; I64_const (Vocabulary.value_bits (Vocabulary.largest integer)); I64_gt_u; overflow ] in
  match (integer, operator) with
  | Vocabulary.I64, Vocabulary.Add -> computed I64_add @ signed_wrap add_overflow
  | Vocabulary.I64, Vocabulary.Subtract -> computed I64_sub @ signed_wrap subtract_overflow
  | Vocabulary.I64, Vocabulary.Multiply ->
      computed I64_mul
      @ minus_one
      @ [ If_i32 ([ a; I64_const Int64.min_int; I64_eq ], [ b; I64_eqz; If_i32 ([ I32_const 0l ], [ Local_get result; b; I64_div_s; a; I64_ne ]) ]); overflow ]
  | Vocabulary.I64, Vocabulary.Divide ->
      nonzero
      @ minus_one
      @ [ a; I64_const Int64.min_int; I64_eq; I32_and; overflow ]
      @ minus_one
      @ [ If_i64 ([ I64_const 0L; a; I64_sub ], [ a; b; I64_div_s ]); Local_set result ]
  | (Vocabulary.I64 | Vocabulary.I32), Vocabulary.Remainder -> nonzero @ minus_one @ [ If_i64 ([ I64_const 0L ], [ a; b; I64_rem_s ]); Local_set result ]
  | Vocabulary.I32, Vocabulary.Divide ->
      nonzero @ minus_one @ [ If_i64 ([ I64_const 0L; a; I64_sub ], [ a; b; I64_div_s ]); Local_set result ] @ narrow
  | Vocabulary.I32, Vocabulary.Add -> computed I64_add @ narrow
  | Vocabulary.I32, Vocabulary.Subtract -> computed I64_sub @ narrow
  | Vocabulary.I32, Vocabulary.Multiply -> computed I64_mul @ narrow
  | Vocabulary.U64, Vocabulary.Add -> computed I64_add @ [ Local_get result; a; I64_lt_u; overflow ]
  | Vocabulary.U64, Vocabulary.Subtract -> computed I64_sub @ [ a; b; I64_lt_u; overflow ]
  | Vocabulary.U64, Vocabulary.Multiply -> computed I64_mul @ divides_back I64_div_u
  | (Vocabulary.U8 | Vocabulary.U32), Vocabulary.Add -> computed I64_add @ unsigned_narrow
  | (Vocabulary.U8 | Vocabulary.U32), Vocabulary.Subtract -> computed I64_sub @ unsigned_narrow
  | (Vocabulary.U8 | Vocabulary.U32), Vocabulary.Multiply -> computed I64_mul @ unsigned_narrow
  | (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.U64), Vocabulary.Divide -> nonzero @ computed I64_div_u
  | (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.U64), Vocabulary.Remainder -> nonzero @ computed I64_rem_u

let length_at = 0
let capacity_at = 8
let elements_at = 16
let header_bytes = 24
let page_bytes = 65536L

let reserved length = max 1 length
let width = function Vocabulary.U8 -> One | Vocabulary.U32 | Vocabulary.I32 -> Four | Vocabulary.U64 | Vocabulary.I64 -> Eight
let widths = Vocabulary.listed (function One -> Some Four | Four -> Some Eight | Eight -> None) One
let width_bytes = function One -> 1 | Four -> 4 | Eight -> 8

let loaded : type k. k Vocabulary.scalar -> int -> instr =
 fun scalar offset ->
  match scalar with
  | Vocabulary.Integer_scalar Vocabulary.U8 -> I64_load8_u offset
  | Vocabulary.Integer_scalar Vocabulary.U32 -> I64_load32_u offset
  | Vocabulary.Integer_scalar Vocabulary.I32 -> I64_load32_s offset
  | Vocabulary.Integer_scalar (Vocabulary.U64 | Vocabulary.I64) | Vocabulary.F64_scalar -> I64_load offset

let copied w offset = match w with One -> I64_load8_u offset | Four -> I64_load32_u offset | Eight -> I64_load offset
let stored w offset = match w with One -> I64_store8 offset | Four -> I64_store32 offset | Eight -> I64_store offset
let scalar_width : type k. k Vocabulary.scalar -> width = function
  | Vocabulary.Integer_scalar integer -> width integer
  | Vocabulary.F64_scalar -> Eight


let room_of global items = { width = scalar_width (Lower.Array_global.scalar global); slots = reserved (List.length items) }

let array_rooms main =
  List.filter_map
    (function
      | Lower.Set_array_global { global; elements } -> Some (Lower.Array_global.index global, room_of global elements)
      | Lower.Set_global _ | Lower.Main_statement _ -> None)
    main

let f64_operation (operator : Vocabulary.f64_valued Vocabulary.operator) =
  match operator with Vocabulary.Add -> F64_add | Vocabulary.Subtract -> F64_sub | Vocabulary.Multiply -> F64_mul | Vocabulary.Divide -> F64_div

let f64_test = function
  | Vocabulary.Less -> F64_lt
  | Vocabulary.Less_equal -> F64_le
  | Vocabulary.Greater -> F64_gt
  | Vocabulary.Greater_equal -> F64_ge
  | Vocabulary.Equal -> F64_eq
  | Vocabulary.Not_equal -> F64_ne

let test integer relation =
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

let compared : type k. k Vocabulary.scalar -> Vocabulary.relation -> instr -> instr -> instr list =
 fun scalar relation left right ->
  match scalar with
  | Vocabulary.Integer_scalar integer -> [ left; right; test integer relation ]
  | Vocabulary.F64_scalar -> [ left; F64_reinterpret_i64; right; F64_reinterpret_i64; f64_test relation ]

let printer : type k. k Vocabulary.scalar -> channel -> routine =
 fun scalar channel ->
  match scalar with
  | Vocabulary.Integer_scalar integer -> Digits (Vocabulary.signedness integer, channel)
  | Vocabulary.F64_scalar -> Print_f64 channel

let stream_fd = function Stdout -> 1l | Stderr -> 2l
let stream_of = function Out _ -> Stdout | Diagnostic -> Stderr

let write stream =
  [ I32_const (stream_fd stream); I32_const iovec; I32_const 1l; I32_const written; Call (Host Fd_write); Drop ]

let write_text stream text =
  [ I32_const iovec; Message_address text; I32_store 0;
    I32_const iovec; I32_const (Int32.of_int (String.length text)); I32_store 4 ]
  @ write stream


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
    ending = Falls_off;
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
    ending = Gives;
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
    ending = Falls_off;
    code =
      [ Local_get 0; Call (Own F64_text); Local_set t ]
      @ ending
      @ [ I32_const iovec ] @ f64_text_at @ [ I32_store 0; I32_const iovec; Local_get t ] @ f64_text_at @ [ I32_sub; I32_store 4 ]
      @ write (stream_of channel);
  }

let trap_routine trap =
  {
    locals = [];
    ending = Falls_off;
    code =
      write_text Stderr (Vocabulary.trap_text trap)
      @ [ I32_const (Int32.of_int (Vocabulary.trap_status trap)); Call (Host Proc_exit) ];
  }


let charged bytes =
  [ Global_get Heap_used; I64_const (Int64.of_int bytes); I64_add; Global_set Heap_used;
    Global_get Heap_used; I64_const (Int64.of_int Vocabulary.heap_budget_bytes); I64_gt_u; when_true [ Call (Own (Trap Vocabulary.Out_of_memory)) ] ]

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
  let out_of_memory = [ Call (Own (Trap Vocabulary.Machine_out_of_memory)) ] in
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
    ending = Falls_off;
    code =
      charged element_bytes
      @ [ Local_get 1; I32_wrap_i64; Local_set header;
        Local_get header; I64_load length_at; Local_set length;
        Local_get header; I64_load capacity_at; Local_set capacity;
        Local_get length; Local_get capacity; I64_eq; when_true grow;
        Element_address { elements = Behind_header_local header; index = Local length; width = w };
        Local_get value; stored w 0;
        Local_get header; Local_get length; I64_const 1L; I64_add; I64_store length_at ];
  }


type frame = {
  reads : (int, read) Hashtbl.t;
  pointers : (int, elements_at) Hashtbl.t;
  variables : (int, int) Hashtbl.t;
  mutable declared : valtype list;
  mutable next : int;
}

let frame parameters =
  let f = { reads = Hashtbl.create 64; pointers = Hashtbl.create 8; variables = Hashtbl.create 8; declared = []; next = 0 } in
  List.iter
    (fun parameter ->
      let index = match parameter with Lower.Scalar_parameter v -> Lower.Value.index v | Lower.Array_parameter h -> Lower.Header.index h in
      Hashtbl.replace f.reads index (Local f.next);
      f.next <- f.next + 1)
    parameters;
  f

let local f valtype =
  let n = f.next in
  f.next <- n + 1;
  f.declared <- valtype :: f.declared;
  n

let alias f index read = Hashtbl.replace f.reads index read

let local_for f index =
  let n = local f I64 in
  alias f index (Local n);
  n

let pointer_for f index =
  let n = local f I32 in
  Hashtbl.replace f.pointers index (Elements_local n);
  n

let pushed = function Local n -> Local_get n | Bits bits -> I64_const bits | Array_at k -> Array_reference k
let read f index = match Hashtbl.find_opt f.reads index with Some found -> found | None -> failwith "wasm: a value read before it is defined"
let value f v = pushed (read f (Lower.Value.index v))
let header f h = pushed (read f (Lower.Header.index h))
let bounded f b = pushed (read f (Lower.Bounded.index b))

let pointer f e =
  match Hashtbl.find_opt f.pointers (Lower.Elements.index e) with Some n -> n | None -> failwith "wasm: an elements pointer read before it is defined"

let variable f v =
  match Hashtbl.find_opt f.variables (Lower.Var.index v) with
  | Some n -> n
  | None ->
      let n = local f I64 in
      Hashtbl.replace f.variables (Lower.Var.index v) n;
      n

let into f v = Local_set (local_for f (Lower.Value.index v))
let argument f = function Lower.Scalar_argument v -> value f v | Lower.Array_argument h -> header f h
let comparison f (Lower.Compare (relation, left, right)) = compared (Lower.Value.scalar left) relation (value f left) (value f right)
let element_address f found at =
  Element_address { elements = pointer f found; index = read f (Lower.Bounded.index at); width = scalar_width (Lower.Elements.scalar found) }

let rec definition f (Lower.Define (defined, operation)) = define f defined operation

and define : type t. frame -> t -> t Lower.operation -> instr list =
 fun f defined operation ->
  match operation with
  | Lower.Constant v ->
      alias f (Lower.Value.index defined) (Bits (Vocabulary.value_bits v));
      []
  | Lower.F64_constant x ->
      alias f (Lower.Value.index defined) (Bits (Vocabulary.F64.bits x));
      []
  | Lower.Get var -> [ Local_get (variable f var); into f defined ]
  | Lower.Read_global global -> [ Global_get (Global (Lower.Global.index global)); into f defined ]
  | Lower.Arithmetic { operator; left; right } -> (
      let a = value f left in
      let b = value f right in
      match Lower.Value.scalar left with
      | Vocabulary.Integer_scalar integer -> binary integer operator ~a ~b ~result:(local_for f (Lower.Value.index defined))
      | Vocabulary.F64_scalar -> [ a; F64_reinterpret_i64; b; F64_reinterpret_i64; f64_operation operator; I64_reinterpret_f64; into f defined ])
  | Lower.Negate negated -> (
      let x = value f negated in
      match Lower.Value.scalar negated with
      | Vocabulary.Integer_scalar integer -> binary integer Vocabulary.Subtract ~a:(I64_const 0L) ~b:x ~result:(local_for f (Lower.Value.index defined))
      | Vocabulary.F64_scalar -> [ x; I64_const Int64.min_int; I64_xor; into f defined ])
  | Lower.Call { func; arguments } ->
      let pushed = List.map (argument f) arguments in
      pushed @ [ Call (Kava (Lower.Func.index func)); into f defined ]
  | Lower.Sqrt argument -> [ value f argument; F64_reinterpret_i64; F64_sqrt; I64_reinterpret_f64; into f defined ]
  | Lower.To_f64 argument -> (
      let x = value f argument in
      match Lower.Value.scalar argument with
      | Vocabulary.Integer_scalar Vocabulary.U64 -> [ x; F64_convert_i64_u; I64_reinterpret_f64; into f defined ]
      | Vocabulary.Integer_scalar (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.I64) -> [ x; F64_convert_i64_s; I64_reinterpret_f64; into f defined ])
  | Lower.Widened { argument; wider = _ } ->
      alias f (Lower.Value.index defined) (read f (Lower.Value.index argument));
      []
  | Lower.Rounded_to_i64 { argument; rounding } ->
      let x = value f argument in
      let t = local_for f (Lower.Value.index defined) in
      let f64 bits = [ I64_const bits; F64_reinterpret_i64 ] in
      let rounded = [ Local_get t; F64_reinterpret_i64 ] in
      let round = match rounding with Vocabulary.Ties_to_even -> [ F64_reinterpret_i64; F64_nearest; I64_reinterpret_f64 ] | Vocabulary.Toward_zero -> [] in
      (x :: round) @ [ Local_set t ]
      @ rounded @ f64 0xC3E0000000000000L @ [ F64_ge ]
      @ rounded @ f64 0x43E0000000000000L @ [ F64_lt; I32_and; I32_eqz; Trap_if Vocabulary.No_i64 ]
      @ rounded @ [ I64_trunc_f64_s; Local_set t ]
  | Lower.Choose { condition = found; chosen; otherwise } -> (
      let tested = condition f found in
      match (Lower.constant_given chosen, Lower.constant_given otherwise) with
      | Some chosen_bits, Some otherwise_bits -> [ I64_const chosen_bits; I64_const otherwise_bits ] @ tested @ [ Select; into f defined ]
      | None, (Some _ | None) | Some _, None ->
          let t = local f I64 in
          let chosen_code = given f (fun g -> value f g) chosen t in
          let otherwise_code = given f (fun g -> value f g) otherwise t in
          alias f (Lower.Value.index defined) (Local t);
          tested @ [ If (chosen_code, otherwise_code) ])
  | Lower.Global_header global ->
      alias f (Lower.Header.index defined) (Array_at (Lower.Array_global.index global));
      []
  | Lower.Choose_header { condition = found; chosen; otherwise } ->
      let tested = condition f found in
      let t = local f I64 in
      let chosen_code = given f (fun g -> header f g) chosen t in
      let otherwise_code = given f (fun g -> header f g) otherwise t in
      alias f (Lower.Header.index defined) (Local t);
      tested @ [ If (chosen_code, otherwise_code) ]
  | Lower.Length found -> [ header f found; I32_wrap_i64; I64_load length_at; into f defined ]
  | Lower.Elements_pointer found -> [ header f found; I32_wrap_i64; I64_load elements_at; I32_wrap_i64; Local_set (pointer_for f (Lower.Elements.index defined)) ]
  | Lower.Fixed_elements global ->
      Hashtbl.replace f.pointers (Lower.Elements.index defined) (Inline_elements (Lower.Array_global.index global));
      []
  | Lower.Bounds_checked { index; header = found } ->
      alias f (Lower.Bounded.index defined) (read f (Lower.Value.index index));
      [ value f index; header f found; I32_wrap_i64; I64_load length_at; I64_ge_u; Trap_if Vocabulary.Index_out_of_bounds ]
  | Lower.Known_in_bounds index ->
      alias f (Lower.Bounded.index defined) (read f (Lower.Value.index index));
      []
  | Lower.Element_at { elements = found; at } -> [ element_address f found at; loaded (Lower.Elements.scalar found) 0; into f defined ]
  | Lower.Offset { index; by } -> [ bounded f index; I64_const (Int64.of_int (Lower.Small.int by)); I64_add; into f defined ]

and given : type g. frame -> (g -> instr) -> g Lower.giving -> int -> instr list =
 fun f gives { Lower.computed; gives = g } t ->
  let code = List.concat_map (definition f) computed in
  code @ [ gives g; Local_set t ]

and condition f = function
  | Lower.Compared compared -> comparison f compared
  | Lower.And (left, right) ->
      let tested = condition f left in
      let then_tested = right_operand f right in
      tested @ [ If_i32 (then_tested, [ I32_const 0l ]) ]
  | Lower.Or (left, right) ->
      let tested = condition f left in
      let else_tested = right_operand f right in
      tested @ [ If_i32 ([ I32_const 1l ], else_tested) ]
  | Lower.Not negated -> condition f negated @ [ I32_eqz ]

and right_operand f { Lower.computed; gives } =
  let code = List.concat_map (definition f) computed in
  code @ condition f gives

let loop_jumped stepped ifs = function Vocabulary.Break -> [ Br ifs ] | Vocabulary.Continue -> stepped @ [ Br (ifs + 1) ]

let rec statement : type r j. frame -> (frame -> r -> instr list) -> (int -> j -> instr list) -> (r, j) Lower.statement -> instr list =
 fun f returned jumped found ->
  match found with
  | Lower.Compute d -> definition f d
  | Lower.Set (var, v) -> [ value f v; Local_set (variable f var) ]
  | Lower.Set_element { elements = found; at; value = v } -> [ element_address f found at; value f v; stored (scalar_width (Lower.Elements.scalar found)) 0 ]
  | Lower.Push { header = found; value = v } -> [ value f v; header f found; Call (Own (Array_push (scalar_width (Lower.Header.scalar found)))) ]
  | Lower.Print { ending; value = v } -> [ value f v; Call (Own (printer (Lower.Value.scalar v) (Out ending))) ]
  | Lower.Draw_line { x1; y1; x2; y2 } ->
      let shown v ending = [ value f v; Call (Own (Print_f64 (Out ending))) ] in
      let between = write_text Stdout Vocabulary.line_between in
      write_text Stdout Vocabulary.line_start
      @ shown x1 Vocabulary.Same_line @ between @ shown y1 Vocabulary.Same_line @ between @ shown x2 Vocabulary.Same_line @ between
      @ shown y2 Vocabulary.Newline
  | Lower.Expect { at; relation; actual; expected } ->
      let scalar = Lower.Value.scalar actual in
      let shown v = [ value f v; Call (Own (printer scalar Diagnostic)) ] in
      let piece = function
        | Vocabulary.Text text -> write_text Stderr text
        | Vocabulary.Got -> shown actual
        | Vocabulary.Expected -> shown expected
      in
      compared scalar relation (value f actual) (value f expected)
      @ [ I32_eqz;
          when_true
            (List.concat_map piece (Vocabulary.expect_message at relation) @ [ I32_const (Int32.of_int Vocabulary.failure_status); Call (Host Proc_exit) ]) ]
  | Lower.Run { func; arguments } ->
      let pushed = List.map (argument f) arguments in
      pushed @ [ Call (Kava (Lower.Func.index func)) ]
  | Lower.If { condition = found; chosen; otherwise } ->
      let tested = condition f found in
      let inside = List.concat_map (statement f returned (fun ifs jump -> jumped (ifs + 1) jump)) in
      let chosen_code = inside chosen in
      let otherwise_code = inside otherwise in
      tested @ [ If (chosen_code, otherwise_code) ]
  | Lower.While { computed; condition = found; body } ->
      let code = List.concat_map (definition f) computed in
      let tested = condition f found in
      let body_code = List.concat_map (statement f returned (loop_jumped [])) body in
      [ Loop (code @ tested @ [ when_true (body_code @ [ Br 1 ]) ]) ]
  | Lower.Range { counter; lo; hi; proved; body } -> (
      let start = value f lo in
      let c = local_for f (Lower.Value.index counter) in
      List.iter (fun at -> alias f (Lower.Bounded.index at) (Local c)) proved;
      let limit = value f hi in
      let stepped = [ Local_get c; I64_const 1L; I64_add; Local_set c ] in
      let body_code = List.concat_map (statement f returned (loop_jumped stepped)) body in
      match Lower.Value.scalar counter with
      | Vocabulary.Integer_scalar integer ->
          [ start; Local_set c;
            Loop
              [ Local_get c; limit; test integer Vocabulary.Less;
                when_true (body_code @ stepped @ [ Br 1 ]) ] ])
  | Lower.Return r -> returned f r
  | Lower.Loop_jump jump -> jumped 0 jump

let leave = [ Global_get Depth; I32_const 1l; I32_sub; Global_set Depth ]
let returned_value f v = [ value f v ] @ leave @ [ Return ]
let returned_nothing _ () = leave @ [ Return ]
let never_returned _ n = Vocabulary.never n
let never_jumped _ n = Vocabulary.never n

let enter =
  [ Global_get Depth; I32_const 1l; I32_add; Global_set Depth;
    Global_get Depth; I32_const (Int32.of_int Vocabulary.depth_limit); I32_gt_s;
    Trap_if Vocabulary.Call_too_deep ]

let rec valued_code : type k. frame -> k Lower.valued_body -> instr list =
 fun f { Lower.earlier; last } ->
  let code = List.concat_map (statement f returned_value never_jumped) earlier in
  match last with
  | Lower.Ends_with_return v -> code @ [ value f v ]
  | Lower.Ends_with_if { condition = found; chosen; otherwise } ->
      let tested = condition f found in
      let chosen_code = valued_code f chosen in
      let otherwise_code = valued_code f otherwise in
      code @ tested @ [ If_i64 (chosen_code, otherwise_code) ]

let kava_function = function
  | Lower.Valued { id; parameters; body } ->
      let f = frame parameters in
      let code = valued_code f body in
      (Lower.Func.index id, { arguments = List.length parameters; body = { locals = List.rev f.declared; code = enter @ code @ leave; ending = Gives } })
  | Lower.Void { id; parameters; body } ->
      let f = frame parameters in
      let code = List.concat_map (statement f returned_nothing never_jumped) body in
      (Lower.Func.index id, { arguments = List.length parameters; body = { locals = List.rev f.declared; code = enter @ code @ leave; ending = Falls_off } })

let top f = function
  | Lower.Set_global { global; value = v } -> [ value f v; Global_set (Global (Lower.Global.index global)) ]
  | Lower.Set_array_global { global; elements = items } ->
      let place = [ Array_reference (Lower.Array_global.index global); I32_wrap_i64 ] in
      let { width = w; slots } = room_of global items in
      let length = List.length items in
      charged (Vocabulary.element_bytes (Vocabulary.Some_scalar (Lower.Array_global.scalar global)) * length)
      @ place @ [ I64_const (Int64.of_int length); I64_store length_at ]
      @ place @ [ I64_const (Int64.of_int slots); I64_store capacity_at ]
      @ place @ [ Array_reference (Lower.Array_global.index global); I64_const (Int64.of_int header_bytes); I64_add; I64_store elements_at ]
      @ List.concat
          (List.mapi
             (fun k item ->
               [ Element_address { elements = Inline_elements (Lower.Array_global.index global); index = Bits (Int64.of_int k); width = w };
                 value f item; stored w 0 ])
             items)
  | Lower.Main_statement s -> statement f never_returned never_jumped s

let assembled { Lower.functions; main; globals } =
  let f = frame [] in
  let code = List.concat_map (top f) main in
  {
    main = { locals = List.rev f.declared; code; ending = Falls_off };
    globals;
    arrays = array_rooms main;
    functions = List.map kava_function functions;
    digit_routines = List.map (fun c -> (c, digits c)) channels;
    trap_routines = List.map (fun t -> (t, trap_routine t)) Vocabulary.traps;
    push_routines = List.map (fun w -> (w, push_routine w)) widths;
    text_routine = f64_text;
    print_routines = List.map (fun c -> (c, print_f64 c)) outputs;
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
let global_index = function Depth -> 0 | Heap_used -> 1 | Global k -> 2 + k

let shape = function
  | Fd_write_type -> ([ I32; I32; I32; I32 ], [ I32 ])
  | Proc_exit_type -> ([ I32 ], [])
  | I64s { taking; giving } -> (List.init taking (fun _ -> I64), List.init giving (fun _ -> I64))
  | Text_end_type -> ([ I64 ], [ I32 ])

let import_name = function Fd_write -> "fd_write" | Proc_exit -> "proc_exit"
let import_signature = function Fd_write -> Fd_write_type | Proc_exit -> Proc_exit_type

let routine_signature = function
  | Trap _ -> I64s { taking = 0; giving = 0 }
  | Digits _ | Print_f64 _ -> I64s { taking = 1; giving = 0 }
  | F64_text -> Text_end_type
  | Array_push _ -> I64s { taking = 2; giving = 0 }

let routine routine body = (Routine routine, routine_signature routine, body)
let gives_of = function Falls_off -> 0 | Gives -> 1

let position wanted items =
  let rec go i = function
    | [] -> failwith "wasm: an index of something the module never lists"
    | item :: rest -> if item = wanted then i else go (i + 1) rest
  in
  go 0 items


type scope = { depth : int; traps : (Vocabulary.trap * int) list }

let outside = { depth = 0; traps = [] }

type mark = Trap_mark of Vocabulary.trap | Text_mark of string

let rec marks_in code =
  List.concat_map
    (function
      | Trap_if t -> [ Trap_mark t ]
      | Message_address text -> [ Text_mark text ]
      | If (chosen, otherwise) | If_i64 (chosen, otherwise) | If_i32 (chosen, otherwise) -> marks_in chosen @ marks_in otherwise
      | Loop body | Block body -> marks_in body
      | I32_const _ | I64_const _ | Array_reference _ | Local_get _ | Local_set _ | Local_tee _ | Global_get _ | Global_set _
      | I64_add | I64_sub | I64_mul | I64_eq | I64_eqz | I64_xor | I64_and | I64_lt_s | I64_lt_u | I64_gt_s | I64_gt_u
      | I64_le_s | I64_le_u | I64_ge_s | I64_ge_u | I64_ne | I64_rem_s | I64_div_s | I64_div_u | I64_rem_u | I32_add
      | I32_sub | I32_gt_s | I32_eq | I32_or | I32_and | I32_wrap_i64 | I32_eqz | I32_mul | I64_extend_i32_u | Memory_grow
      | I64_or | I64_shr_u | I32_ne | I32_lt_u | I32_lt_s | I32_gt_u | I32_ge_u | I32_div_u | I32_rem_u | I32_load8_u | F64_add | F64_sub | F64_mul
      | F64_div | F64_sqrt | F64_nearest | I64_trunc_f64_s | F64_eq | F64_ne | F64_lt | F64_gt | F64_le | F64_ge | F64_convert_i64_s | F64_convert_i64_u
      | F64_reinterpret_i64 | I64_reinterpret_f64 | Print_scratch
      | I32_store _ | I32_store8 | I64_load _ | I64_load8_u _ | I64_load32_s _ | I64_load32_u _ | I64_store _
      | I64_store8 _ | I64_store32 _ | Call _ | Drop | Select | Br _ | Br_if _ | Return | Unreachable
      | Element_address _ | Copy_elements _ ->
          [])
    code

let traps_in code = List.filter_map (function Trap_mark t -> Some t | Text_mark _ -> None) (marks_in code)
let texts_in code = List.filter_map (function Text_mark text -> Some text | Trap_mark _ -> None) (marks_in code)

let rec instr array_at scratch_at text_at index scope bytes =
  let byte n = Buffer.add_char bytes (Char.chr n) in
  let block kind body =
    byte kind;
    List.iter (instr array_at scratch_at text_at index { scope with depth = scope.depth + 1 } bytes) body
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
  | Message_address text ->
      byte 0x41;
      signed64 bytes (Int64.of_int32 (text_at text))
  | Element_address { elements; index = i; width = w } ->
      let scaled = [ pushed i; I32_wrap_i64; I32_const (Int32.of_int (width_bytes w)); I32_mul; I32_add ] in
      List.iter (instr array_at scratch_at text_at index scope bytes)
        (match (elements, i) with
        | Elements_local local, (Local _ | Bits _ | Array_at _) -> Local_get local :: scaled
        | Behind_header_local local, (Local _ | Bits _ | Array_at _) -> [ Local_get local; I64_load elements_at; I32_wrap_i64 ] @ scaled
        | Inline_elements k, Bits at -> [ I32_const (Int32.of_int (array_at k + header_bytes + (Int64.to_int at * width_bytes w))) ]
        | Inline_elements k, (Local _ | Array_at _) -> I32_const (Int32.of_int (array_at k + header_bytes)) :: scaled)
  | Copy_elements { header; block; counter; length; width = w } ->
      List.iter (instr array_at scratch_at text_at index scope bytes)
        [ I64_const 0L; Local_set counter;
          Loop
            [ Local_get block; I32_wrap_i64; Local_get counter; I32_wrap_i64; I32_const (Int32.of_int (width_bytes w)); I32_mul;
              I32_add; Element_address { elements = Behind_header_local header; index = Local counter; width = w }; copied w 0;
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

let with_trap_blocks array_at scratch_at text_at index bytes ending code =
  match List.filter (fun t -> List.mem t (traps_in code)) Vocabulary.traps with
  | [] -> (
      List.iter (instr array_at scratch_at text_at index outside bytes) code)
  | used ->
      let k = List.length used in
      for _ = 0 to k do
        Buffer.add_string bytes "\x02\x40"
      done;
      let inner = { depth = k + 1; traps = List.mapi (fun i t -> (t, k - i)) used } in
      List.iter (instr array_at scratch_at text_at index inner bytes) code;
      instr array_at scratch_at text_at index outside bytes (match ending with Gives -> Return | Falls_off -> Br k);
      List.iter
        (fun t ->
          Buffer.add_char bytes '\x0b';
          instr array_at scratch_at text_at index outside bytes (Call (Own (Trap t)));
          instr array_at scratch_at text_at index outside bytes Unreachable)
        used;
      Buffer.add_char bytes '\x0b';
      (match ending with Gives -> instr array_at scratch_at text_at index outside bytes Unreachable | Falls_off -> ())

let function_body array_at scratch_at text_at index bytes { locals; code; ending } =
  let content = Buffer.create 64 in
  vector content locals (fun b t ->
      unsigned b 1;
      Buffer.add_char b (valtype t));
  with_trap_blocks array_at scratch_at text_at index content ending code;
  Buffer.add_char content '\x0b';
  unsigned bytes (Buffer.length content);
  Buffer.add_buffer bytes content

let array_places messages arrays =
  let messages_end = Int32.to_int message_at + String.length (String.concat "" messages) in
  let first = (messages_end + 7) / 8 * 8 in
  let places = Hashtbl.create 8 in
  let data_end =
    List.fold_left
      (fun at (k, { width = w; slots }) ->
        Hashtbl.replace places k at;
        (at + header_bytes + (width_bytes w * slots) + 7) / 8 * 8)
      first arrays
  in
  (data_end, places)

let distinct texts = List.fold_left (fun found text -> if List.mem text found then found else found @ [ text ]) [] texts

let encode { main; globals; arrays; functions; digit_routines; trap_routines; push_routines; text_routine; print_routines } =
  let messages =
    distinct
      (List.concat_map (fun (_, { locals = _; code; ending = _ }) -> texts_in code) trap_routines
      @ texts_in main.code
      @ List.concat_map (fun (_, { arguments = _; body = { locals = _; code; ending = _ } }) -> texts_in code) functions
      @ List.concat_map (fun (_, { locals = _; code; ending = _ }) -> texts_in code) digit_routines
      @ List.concat_map (fun (_, { locals = _; code; ending = _ }) -> texts_in code) push_routines
      @ texts_in text_routine.code
      @ List.concat_map (fun (_, { locals = _; code; ending = _ }) -> texts_in code) print_routines)
  in
  let text_at = message_offset messages in
  let data_end, places = array_places messages arrays in
  let array_at k = Hashtbl.find places k in
  let scratch_at = data_end in
  let memory_end = scratch_at + scratch_bytes_of_any_f64 in
  let entries =
    [ (Start, I64s { taking = 0; giving = 0 }, main) ]
    @ List.map (fun (c, body) -> routine (Digits c) body) digit_routines
    @ List.map (fun (t, body) -> routine (Trap t) body) trap_routines
    @ List.map (fun (w, body) -> routine (Array_push w) body) push_routines
    @ List.map (fun (i, { arguments; body }) -> (Kava_function i, I64s { taking = arguments; giving = gives_of body.ending }, body)) functions
    @ [ routine F64_text text_routine ]
    @ List.map (fun (c, body) -> routine (Print_f64 c) body) print_routines
  in
  let defined = List.map (fun (d, _, _) -> d) entries in
  let defined_index d = List.length imports + position d defined in
  let index = function
    | Host i -> position i imports
    | Own r -> defined_index (Routine r)
    | Kava i -> defined_index (Kava_function i)
  in
  let signatures = List.sort_uniq compare ([ Fd_write_type; Proc_exit_type ] @ List.map (fun (_, signature, _) -> signature) entries) in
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
      vector b entries (fun b (_, signature, _) -> unsigned b (type_index signature)));
  section out 5 (fun b ->
      unsigned b 1;
      Buffer.add_char b '\x00';
      unsigned b ((memory_end + 65535) / 65536));
  section out 6 (fun b ->
      vector b (Depth :: Heap_used :: List.init globals (fun k -> Global k)) (fun b g ->
          let kind, zero = match g with Depth -> (I32, I32_const 0l) | Heap_used | Global _ -> (I64, I64_const 0L) in
          Buffer.add_char b (valtype kind);
          Buffer.add_char b '\x01';
          instr array_at scratch_at text_at index outside b zero;
          Buffer.add_char b '\x0b'));
  section out 7 (fun b ->
      vector b [ ("_start", '\x00', defined_index Start); ("memory", '\x02', 0) ] (fun b (field, kind, i) ->
          name b field;
          Buffer.add_char b kind;
          unsigned b i));
  section out 10 (fun b ->
      vector b (List.map (fun (_, _, body) -> body) entries) (function_body array_at scratch_at text_at index));
  section out 11 (fun b ->
      unsigned b 1;
      Buffer.add_char b '\x00';
      instr array_at scratch_at text_at index outside b (I32_const message_at);
      Buffer.add_char b '\x0b';
      name b (String.concat "" messages));
  Buffer.contents out

let hoisting = Lower.Function_wide
let run program = encode (assembled program)
