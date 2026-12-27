type valtype = I32 | I64
type import = Fd_write | Proc_exit
type channel = Out of Check.ending | Diagnostic
type width = One | Four | Eight
type room = { width : width; slots : int }
type routine = Digits of (Check.signedness * channel) | Trap of Check.trap | Array_push of width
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
  | Br of int
  | Br_if of int
  | Return
  | Unreachable
  | Trap_if of Check.trap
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
  digit_routines : ((Check.signedness * channel) * body) list;
  trap_routines : (Check.trap * body) list;
  push_routines : (width * body) list;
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

let channels =
  List.concat_map
    (fun channel -> List.map (fun signedness -> (signedness, channel)) Check.signednesses)
    (Check.listed (function Out Check.Newline -> Some (Out Check.Same_line) | Out Check.Same_line -> Some Diagnostic | Diagnostic -> None) (Out Check.Newline))

let add_overflow ~a ~b ~result = [ Local_get a; Local_get result; I64_xor; Local_get b; Local_get result; I64_xor ]
let subtract_overflow ~a ~b ~result = [ Local_get a; Local_get b; I64_xor; Local_get a; Local_get result; I64_xor ]

let binary a integer (operator : Check.integer_valued Check.operator) =
  let b = a + 1 in
  let result = a + 2 in
  let overflow = Trap_if (Check.Overflow integer) in
  let minus_one = [ Local_get b; I64_const (-1L); I64_eq ] in
  let nonzero = [ Local_get b; I64_eqz; Trap_if Check.Division_by_zero ] in
  let computed op = [ Local_get a; Local_get b; op; Local_set result ] in
  let signed_wrap sign = sign ~a ~b ~result @ [ I64_and; I64_const 0L; I64_lt_s; overflow ] in
  let divides_back divide =
    [ Local_get b; I64_eqz;
      If_i32 ([ I32_const 0l ], [ Local_get result; Local_get b; divide; Local_get a; I64_ne ]); overflow ]
  in
  let narrow =
    [ Local_get result; I64_const (Check.value_bits (Check.least integer)); I64_lt_s;
      Local_get result; I64_const (Check.value_bits (Check.largest integer)); I64_gt_s; I32_or; overflow ]
  in
  let unsigned_narrow =
    [ Local_get result; I64_const (Check.value_bits (Check.largest integer)); I64_gt_u; overflow ]
  in
  let body =
    match (integer, operator) with
    | Check.I64, Check.Add -> computed I64_add @ signed_wrap add_overflow
    | Check.I64, Check.Subtract -> computed I64_sub @ signed_wrap subtract_overflow
    | Check.I64, Check.Multiply ->
        computed I64_mul
        @ minus_one
        @ [ If_i32
              ( [ Local_get a; I64_const Int64.min_int; I64_eq ],
                [ Local_get b; I64_eqz;
                  If_i32 ([ I32_const 0l ], [ Local_get result; Local_get b; I64_div_s; Local_get a; I64_ne ]) ] );
            overflow ]
    | Check.I64, Check.Divide ->
        nonzero
        @ minus_one
        @ [ Local_get a; I64_const Int64.min_int; I64_eq; I32_and; overflow ]
        @ minus_one
        @ [ If_i64 ([ I64_const 0L; Local_get a; I64_sub ], [ Local_get a; Local_get b; I64_div_s ]); Local_set result ]
    | (Check.I64 | Check.I32), Check.Remainder ->
        nonzero @ minus_one @ [ If_i64 ([ I64_const 0L ], [ Local_get a; Local_get b; I64_rem_s ]); Local_set result ]
    | Check.I32, Check.Divide ->
        nonzero
        @ minus_one
        @ [ If_i64 ([ I64_const 0L; Local_get a; I64_sub ], [ Local_get a; Local_get b; I64_div_s ]); Local_set result ]
        @ narrow
    | Check.I32, Check.Add -> computed I64_add @ narrow
    | Check.I32, Check.Subtract -> computed I64_sub @ narrow
    | Check.I32, Check.Multiply -> computed I64_mul @ narrow
    | Check.U64, Check.Add -> computed I64_add @ [ Local_get result; Local_get a; I64_lt_u; overflow ]
    | Check.U64, Check.Subtract -> computed I64_sub @ [ Local_get a; Local_get b; I64_lt_u; overflow ]
    | Check.U64, Check.Multiply -> computed I64_mul @ divides_back I64_div_u
    | (Check.U8 | Check.U32), Check.Add -> computed I64_add @ unsigned_narrow
    | (Check.U8 | Check.U32), Check.Subtract -> computed I64_sub @ unsigned_narrow
    | (Check.U8 | Check.U32), Check.Multiply -> computed I64_mul @ unsigned_narrow
    | (Check.U8 | Check.U32 | Check.U64), Check.Divide -> nonzero @ computed I64_div_u
    | (Check.U8 | Check.U32 | Check.U64), Check.Remainder -> nonzero @ computed I64_rem_u
  in
  [ Local_set b; Local_set a ] @ body @ [ Local_get result ]

let reference = function
  | Check.Local_held local -> [ Local_get (Check.Array_local.index local) ]
  | Check.Global_held global -> [ Array_reference (Check.Array_global.index global) ]

let address held = reference held @ [ I32_wrap_i64 ]
let length_at = 0
let capacity_at = 8
let elements_at = 16
let header_bytes = 24
let page_bytes = 65536L

let reserved length = max 1 length
let width = function Check.U8 -> One | Check.U32 | Check.I32 -> Four | Check.U64 | Check.I64 -> Eight
let widths = Check.listed (function One -> Some Four | Four -> Some Eight | Eight -> None) One
let width_bytes = function One -> 1 | Four -> 4 | Eight -> 8

let loaded : type k. k Check.held -> int -> instr =
 fun held offset ->
  match Check.held_scalar held with
  | Check.Integer_scalar Check.U8 -> I64_load8_u offset
  | Check.Integer_scalar Check.U32 -> I64_load32_u offset
  | Check.Integer_scalar Check.I32 -> I64_load32_s offset
  | Check.Integer_scalar (Check.U64 | Check.I64) -> I64_load offset

let copied w offset = match w with One -> I64_load8_u offset | Four -> I64_load32_u offset | Eight -> I64_load offset
let stored w offset = match w with One -> I64_store8 offset | Four -> I64_store32 offset | Eight -> I64_store offset
let held_width : type k. k Check.held -> width =
 fun held -> match Check.held_scalar held with Check.Integer_scalar integer -> width integer

let hoisted h held = List.find_map (fun (found, pointer) -> if Check.same_array found (Check.Some_held held) then Some pointer else None) h

let element h held index =
  let elements =
    match hoisted h held with
    | Some pointer -> Hoisted pointer
    | None -> Behind (Array_header (Check.Some_held held))
  in
  [ Element_address { elements; index; width = held_width held } ]

let within held index =
  [ Local_get index ] @ address held @ [ I64_load length_at; I64_ge_u; Trap_if Check.Index_out_of_bounds ]

let rec operand : type k. (Check.some_held * int) list -> int -> k Check.operand -> instr list =
 fun h a -> function
  | Check.Constant value -> [ I64_const (Check.value_bits value) ]
  | Check.Read local -> [ Local_get (Check.Local.index local) ]
  | Check.Read_global global -> [ Global_get (Global (Check.Global.index global)) ]
  | Check.Call { func; arguments } -> List.concat_map (argument h a) arguments @ [ Call (Kava (Check.Func.index func)) ]
  | Check.Index { held; index } -> arithmetic h a index @ [ Local_set a ] @ within held a @ element h held a @ [ loaded held 0 ]
  | Check.Index_proved proof ->
      let held = Check.Proof.held proof in
      element h held (Check.Local.index (Check.Proof.counter proof)) @ [ loaded held 0 ]
  | Check.Length held -> address held @ [ I64_load length_at ]

and argument h a = function Check.Scalar_argument e -> expr h a e | Check.Array_argument chosen -> array_expr h a chosen

and array_expr : type k. (Check.some_held * int) list -> int -> k Check.array_expr -> instr list =
 fun h a -> function
  | Check.Held held -> reference held
  | Check.Choose_held { condition; chosen; otherwise } ->
      comparison h a condition @ [ If_i64 (array_expr h a chosen, array_expr h a otherwise) ]

and arithmetic : type k. (Check.some_held * int) list -> int -> k Check.arithmetic -> instr list =
 fun h a -> function
  | Check.Operand o -> operand h a o
  | Check.Binary (operator, left, right) -> (
      arithmetic h a left @ arithmetic h a right
      @ match Check.arithmetic_scalar left with Check.Integer_scalar integer -> binary a integer operator)

and expr : type k. (Check.some_held * int) list -> int -> k Check.expr -> instr list =
 fun h a -> function
  | Check.Arithmetic s -> arithmetic h a s
  | Check.Choose { condition; chosen; otherwise } -> (
      match (Check.as_constant chosen, Check.as_constant otherwise) with
      | Some chosen, Some otherwise ->
          [ I64_const (Check.value_bits chosen); I64_const (Check.value_bits otherwise) ] @ comparison h a condition @ [ Select ]
      | None, (Some _ | None) | Some _, None -> comparison h a condition @ [ If_i64 (expr h a chosen, expr h a otherwise) ])

and comparison h a = function
  | Check.Compare (relation, left, right) -> (
      arithmetic h a left @ arithmetic h a right
      @ match Check.arithmetic_scalar left with Check.Integer_scalar integer -> [ test integer relation ])

and test integer relation =
  match (Check.signedness integer, relation) with
  | (Check.Signed | Check.Unsigned), Check.Equal -> I64_eq
  | (Check.Signed | Check.Unsigned), Check.Not_equal -> I64_ne
  | Check.Signed, Check.Less -> I64_lt_s
  | Check.Unsigned, Check.Less -> I64_lt_u
  | Check.Signed, Check.Less_equal -> I64_le_s
  | Check.Unsigned, Check.Less_equal -> I64_le_u
  | Check.Signed, Check.Greater -> I64_gt_s
  | Check.Unsigned, Check.Greater -> I64_gt_u
  | Check.Signed, Check.Greater_equal -> I64_ge_s
  | Check.Unsigned, Check.Greater_equal -> I64_ge_u

let store h a local value = expr h a value @ [ Local_set (Check.Local.index local) ]

let write fd =
  [ I32_const fd; I32_const iovec; I32_const 1l; I32_const written; Call (Host Fd_write); Drop ]

let write_text messages fd text =
  [ I32_const iovec; I32_const (message_offset messages text); I32_store 0;
    I32_const iovec; I32_const (Int32.of_int (String.length text)); I32_store 4 ]
  @ write fd

let rec step returning messages h a = function
  | Check.If { condition; chosen; otherwise } ->
      comparison h a condition
      @ [ If (List.concat_map (step returning messages h a) chosen, List.concat_map (step returning messages h a) otherwise) ]
  | Check.Run { func; arguments } -> List.concat_map (argument h a) arguments @ [ Call (Kava (Check.Func.index func)) ]
  | Check.Return r -> returning h a r
  | Check.Print { ending; value } -> (
      expr h a value
      @ match Check.expr_scalar value with
        | Check.Integer_scalar integer -> [ Call (Own (Digits (Check.signedness integer, Out ending))) ])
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
      @ element h held (Check.Local.index (Check.Proof.counter proof))
      @ [ Local_get (a + 1); stored (held_width held) 0 ]
  | Check.Push { held; value } -> expr h a value @ reference held @ [ Call (Own (Array_push (held_width held))) ]
  | Check.Expect { at; relation; actual; expected } ->
      let integer = match Check.arithmetic_scalar actual with Check.Integer_scalar integer -> integer in
      let shown local = [ Local_get local; Call (Own (Digits (Check.signedness integer, Diagnostic))) ] in
      let piece = function
        | Check.Text text -> write_text messages 2l text
        | Check.Got -> shown a
        | Check.Expected -> shown (a + 1)
      in
      arithmetic h a actual @ arithmetic h a expected
      @ [ Local_set (a + 1); Local_set a; Local_get a; Local_get (a + 1); test integer relation; I32_eqz;
          when_true
            (List.concat_map piece (Check.expect_message at relation)
            @ [ I32_const (Int32.of_int Check.failure_status); Call (Host Proc_exit) ]) ]

let looped returning messages h a = function
  | Check.Bind_each (Check.Store { local; init }) -> store h a local init
  | Check.Each s -> step returning messages h a s

let statement returning messages a = function
  | Check.Bind (Check.Store { local; init }) -> store [] a local init
  | Check.Step s -> step returning messages [] a s
  | Check.While { condition; body } ->
      [ Loop (comparison [] a condition @ [ when_true (List.concat_map (looped returning messages [] a) body @ [ Br 1 ]) ]) ]
  | Check.Range { counter = counter_local; limit = limit_local; lo; hi; body; lengths; guard } ->
      let counter = Check.Local.index counter_local and limit = Check.Local.index limit_local in
      let fixed = match lengths with Check.Lengths_may_change -> [] | Check.Lengths_fixed indexed -> indexed in
      let h = List.mapi (fun k held -> (held, a + List.length scratch + k)) fixed in
      let integer = match Check.arithmetic_scalar lo with Check.Integer_scalar integer -> integer in
      let loop body =
        [ Loop
            ([ Local_get counter; Local_get limit; test integer Check.Less ]
            @ [ when_true
                  (List.concat_map (looped returning messages h a) body
                  @ [ Local_get counter; I64_const 1L; I64_add; Local_set counter; Br 1 ]) ]) ]
      in
      arithmetic [] a lo @ [ Local_set counter ] @ arithmetic [] a hi @ [ Local_set limit ]
      @ List.concat_map (fun (held, pointer) -> [ Elements_pointer (Array_header held); Local_set pointer ]) h
      @ (match guard with
        | Check.Unguarded -> loop body
        | Check.Guarded_by guard ->
            let holds, fast = Check.guarded_loop ~limit:limit_local guard body in
            comparison [] a holds @ [ If (loop fast, loop body) ])

let pointer_locals most = List.init most (fun _ -> I32)

let leave = [ Global_get Depth; I32_const 1l; I32_sub; Global_set Depth ]
let returned h a value = expr h a value @ leave @ [ Return ]
let left _ _ () = leave @ [ Return ]
let never _ _ (n : Check.nothing) = match n with _ -> .

let digits (signedness, channel) =
  let value = 0 in
  let at = 1 in
  let negative = 2 in
  let remainder = 3 in
  let fd, finish =
    match channel with
    | Out Check.Newline -> (1l, [ I32_const (Int32.pred digits_end); Local_tee at; I32_const 10l; I32_store8 ])
    | Out Check.Same_line -> (1l, [ I32_const digits_end; Local_set at ])
    | Diagnostic -> (2l, [ I32_const digits_end; Local_set at ])
  in
  let digit, step_down, sign, setup =
    match signedness with
    | Check.Signed ->
        ( [ Local_get value; I64_const 10L; I64_rem_s; Local_set remainder;
            I64_const 0L; Local_get remainder; I64_sub; Local_get remainder; Local_get negative; Select ],
          I64_div_s,
          [ Local_get negative; when_true [ Local_get at; I32_const 1l; I32_sub; Local_tee at; I32_const 45l; I32_store8 ] ],
          [ Local_get value; I64_const 0L; I64_lt_s; Local_set negative ] )
    | Check.Unsigned -> ([ Local_get value; I64_const 10L; I64_rem_u ], I64_div_u, [], [])
  in
  let locals = match signedness with Check.Signed -> [ I32; I32; I64 ] | Check.Unsigned -> [ I32 ] in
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
      @ write fd;
  }

let trap_routine messages trap =
  {
    locals = [];
    code =
      write_text messages 2l (Check.trap_text trap)
      @ [ I32_const (Int32.of_int (Check.trap_status trap)); Call (Host Proc_exit) ];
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
  let out_of_memory = [ Call (Own (Trap Check.Out_of_memory)) ] in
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
  let enter =
    [ Global_get Depth; I32_const 1l; I32_add; Global_set Depth;
      Global_get Depth; I32_const (Int32.of_int Check.depth_limit); I32_gt_s;
      Trap_if Check.Call_too_deep ]
  in
  let giving, code =
    match f with
    | Check.Valued { id = _; body } -> (1, enter @ List.concat_map (statement returned messages a) body)
    | Check.Void { id = _; body } -> (0, enter @ List.concat_map (statement left messages a) body @ leave)
  in
  { arguments; giving; body = { locals = List.init (a - arguments) (fun _ -> I64) @ scratch @ pointer_locals (Check.function_most_indexed f); code } }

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
  | Check.Statement s -> statement never messages a s

let lower ({ Check.functions; main } as checked) =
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
        (function Check.Some_scalar (Check.Integer_scalar integer), length -> { width = width integer; slots = reserved length })
        (Check.main_arrays checked);
    functions = List.map (fun f -> (Check.function_index f, kava_function messages f)) functions;
    digit_routines = List.map (fun c -> (c, digits c)) channels;
    trap_routines = List.map (fun t -> (t, trap_routine messages t)) Check.traps;
    push_routines = List.map (fun w -> (w, push_routine w)) widths;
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
type signature = Fd_write_type | Proc_exit_type | I64s of { taking : int; giving : int }

let imports = [ Fd_write; Proc_exit ]
let global_index = function Depth -> 0 | Global k -> 1 + k

let shape = function
  | Fd_write_type -> ([ I32; I32; I32; I32 ], [ I32 ])
  | Proc_exit_type -> ([ I32 ], [])
  | I64s { taking; giving } -> (List.init taking (fun _ -> I64), List.init giving (fun _ -> I64))

let import_name = function Fd_write -> "fd_write" | Proc_exit -> "proc_exit"
let import_signature = function Fd_write -> Fd_write_type | Proc_exit -> Proc_exit_type

let defined_signature functions = function
  | Start | Routine (Trap _) -> I64s { taking = 0; giving = 0 }
  | Routine (Digits _) -> I64s { taking = 1; giving = 0 }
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


type scope = { depth : int; traps : (Check.trap * int) list }

let outside = { depth = 0; traps = [] }

let rec traps_in code =
  List.concat_map
    (function
      | Trap_if t -> [ t ]
      | If (chosen, otherwise) | If_i64 (chosen, otherwise) | If_i32 (chosen, otherwise) -> traps_in chosen @ traps_in otherwise
      | Loop body -> traps_in body
      | I32_const _ | I64_const _ | Array_reference _ | Local_get _ | Local_set _ | Local_tee _ | Global_get _ | Global_set _
      | I64_add | I64_sub | I64_mul | I64_eq | I64_eqz | I64_xor | I64_and | I64_lt_s | I64_lt_u | I64_gt_s | I64_gt_u
      | I64_le_s | I64_le_u | I64_ge_s | I64_ge_u | I64_ne | I64_rem_s | I64_div_s | I64_div_u | I64_rem_u | I32_add
      | I32_sub | I32_gt_s | I32_eq | I32_or | I32_and | I32_wrap_i64 | I32_eqz | I32_mul | I64_extend_i32_u | Memory_grow
      | I32_store _ | I32_store8 | I64_load _ | I64_load8_u _ | I64_load32_s _ | I64_load32_u _ | I64_store _
      | I64_store8 _ | I64_store32 _ | Call _ | Drop | Select | Br _ | Br_if _ | Return | Unreachable
      | Elements_pointer _ | Element_address _ | Copy_elements _ ->
          [])
    code

let rec instr array_at index scope bytes =
  let byte n = Buffer.add_char bytes (Char.chr n) in
  let block kind body =
    byte kind;
    List.iter (instr array_at index { scope with depth = scope.depth + 1 } bytes) body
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
      List.iter (instr array_at index scope bytes) (at @ [ I64_load elements_at; I32_wrap_i64 ])
  | Element_address { elements; index = i; width = w } ->
      let pointer = match elements with Hoisted local -> Local_get local | Behind header -> Elements_pointer header in
      List.iter (instr array_at index scope bytes)
        [ pointer; Local_get i; I32_wrap_i64; I32_const (Int32.of_int (width_bytes w)); I32_mul; I32_add ]
  | Copy_elements { header; block; counter; length; width = w } ->
      List.iter (instr array_at index scope bytes)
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

let with_trap_blocks array_at index bytes results code =
  match List.filter (fun t -> List.mem t (traps_in code)) Check.traps with
  | [] -> List.iter (instr array_at index outside bytes) code
  | used ->
      let k = List.length used in
      for _ = 0 to k do
        Buffer.add_string bytes "\x02\x40"
      done;
      let inner = { depth = k + 1; traps = List.mapi (fun i t -> (t, k - i)) used } in
      List.iter (instr array_at index inner bytes) code;
      instr array_at index outside bytes (Br k);
      List.iter
        (fun t ->
          Buffer.add_char bytes '\x0b';
          instr array_at index outside bytes (Call (Own (Trap t)));
          instr array_at index outside bytes Unreachable)
        used;
      Buffer.add_char bytes '\x0b';
      (match results with [] -> () | _ :: _ -> instr array_at index outside bytes Unreachable)

let function_body array_at index bytes (results, { locals; code }) =
  let content = Buffer.create 64 in
  vector content locals (fun b t ->
      unsigned b 1;
      Buffer.add_char b (valtype t));
  with_trap_blocks array_at index content results code;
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

let encode { main; globals; arrays; functions; digit_routines; trap_routines; push_routines; messages } =
  let data_end, places = array_places messages arrays in
  let array_at k = List.nth places k in
  let defined =
    [ Start ]
    @ List.map (fun (c, _) -> Routine (Digits c)) digit_routines
    @ List.map (fun (t, _) -> Routine (Trap t)) trap_routines
    @ List.map (fun (w, _) -> Routine (Array_push w)) push_routines
    @ List.map (fun (i, _) -> Kava_function i) functions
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
      unsigned b ((data_end + 65535) / 65536));
  section out 6 (fun b ->
      vector b (Depth :: List.init globals (fun k -> Global k)) (fun b g ->
          let kind, zero = match g with Depth -> (I32, I32_const 0l) | Global _ -> (I64, I64_const 0L) in
          Buffer.add_char b (valtype kind);
          Buffer.add_char b '\x01';
          instr array_at index outside b zero;
          Buffer.add_char b '\x0b'));
  section out 7 (fun b ->
      vector b [ ("_start", '\x00', defined_index Start); ("memory", '\x02', 0) ] (fun b (field, kind, i) ->
          name b field;
          Buffer.add_char b kind;
          unsigned b i));
  section out 10 (fun b ->
      vector b (List.map (fun d -> (snd (shape (defined_signature functions d)), body d)) defined) (function_body array_at index));
  section out 11 (fun b ->
      unsigned b 1;
      Buffer.add_char b '\x00';
      instr array_at index outside b (I32_const message_at);
      Buffer.add_char b '\x0b';
      name b (String.concat "" messages));
  Buffer.contents out

let run checked = encode (lower checked)
