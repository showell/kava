type valtype = I32 | I64
type import = Fd_write | Proc_exit
type routine = Print_i64 | Print_u64 | Trap of Check.trap
type func = Host of import | Own of routine | Kava of int
type global = Depth

type instr =
  | I32_const of Int32.t
  | I64_const of Int64.t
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
  | I64_ne
  | I64_rem_s
  | I64_div_s
  | I64_div_u
  | I64_rem_u
  | I32_add
  | I32_sub
  | I32_gt_s
  | I32_or
  | I32_and
  | I32_wrap_i64
  | I32_store of int
  | I32_store8
  | Call of func
  | Drop
  | Select
  | If of instr list
  | If_i64 of instr list * instr list
  | If_i32 of instr list * instr list
  | Loop of instr list
  | Br of int
  | Br_if of int

type body = { locals : valtype list; code : instr list }

type wasm_module = {
  main : body;
  functions : (int * body) list;
  print_i64 : body;
  print_u64 : body;
  trap_routines : (Check.trap * body) list;
  messages : (Check.trap * string) list;
}

let iovec = 0l
let written = 8l
let message_at = 48l
let digits_end = message_at
let scratch = [ I64; I64; I64 ]

let message_offset messages trap =
  let rec go at = function
    | [] -> failwith "wasm: a trap the module's messages never list"
    | (t, text) :: rest -> if t = trap then at else go (Int32.add at (Int32.of_int (String.length text))) rest
  in
  go message_at messages

let add_overflow ~a ~b ~result = [ Local_get a; Local_get result; I64_xor; Local_get b; Local_get result; I64_xor ]
let subtract_overflow ~a ~b ~result = [ Local_get a; Local_get b; I64_xor; Local_get a; Local_get result; I64_xor ]

let bits = function
  | Check.U8_value v -> Check.U8.bits v
  | Check.U32_value v -> Check.U32.bits v
  | Check.I32_value v -> Int64.of_int32 v
  | Check.U64_value v -> Check.U64.bits v
  | Check.I64_value v -> v

let binary a integer operator =
  let b = a + 1 in
  let result = a + 2 in
  let trap t = [ Call (Own (Trap t)) ] in
  let overflow = trap (Check.Overflow integer) in
  let minus_one = [ Local_get b; I64_const (-1L); I64_eq ] in
  let nonzero = [ Local_get b; I64_eqz; If (trap Check.Division_by_zero) ] in
  let computed op = [ Local_get a; Local_get b; op; Local_set result ] in
  let signed_wrap sign = sign ~a ~b ~result @ [ I64_and; I64_const 0L; I64_lt_s; If overflow ] in
  let divides_back divide =
    [ Local_get b; I64_eqz;
      If_i32 ([ I32_const 0l ], [ Local_get result; Local_get b; divide; Local_get a; I64_ne ]); If overflow ]
  in
  let narrow =
    [ Local_get result; I64_const (bits (Check.least integer)); I64_lt_s;
      Local_get result; I64_const (bits (Check.largest integer)); I64_gt_s; I32_or; If overflow ]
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
            If overflow ]
    | Check.I64, Check.Divide ->
        nonzero
        @ minus_one
        @ [ Local_get a; I64_const Int64.min_int; I64_eq; I32_and; If overflow ]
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
    | Check.U64, Check.Add -> computed I64_add @ [ Local_get result; Local_get a; I64_lt_u; If overflow ]
    | Check.U64, Check.Subtract -> computed I64_sub @ [ Local_get a; Local_get b; I64_lt_u; If overflow ]
    | Check.U64, Check.Multiply -> computed I64_mul @ divides_back I64_div_u
    | (Check.U8 | Check.U32), Check.Add -> computed I64_add @ narrow
    | (Check.U8 | Check.U32), Check.Subtract -> computed I64_sub @ narrow
    | (Check.U8 | Check.U32), Check.Multiply -> computed I64_mul @ narrow
    | (Check.U8 | Check.U32 | Check.U64), Check.Divide -> nonzero @ computed I64_div_u
    | (Check.U8 | Check.U32 | Check.U64), Check.Remainder -> nonzero @ computed I64_rem_u
  in
  [ Local_set b; Local_set a ] @ body @ [ Local_get result ]

let rec operand a = function
  | Check.Constant value -> [ I64_const (bits value) ]
  | Check.Read local -> [ Local_get (Check.Local.index local) ]
  | Check.Call { func; argument } -> expr a argument @ [ Call (Kava (Check.Func.index func)) ]

and arithmetic a = function
  | Check.Operand o -> operand a o
  | Check.Binary (operator, left, right) ->
      arithmetic a left @ arithmetic a right @ binary a (Check.arithmetic_integer left) operator

and expr a = function
  | Check.Arithmetic s -> arithmetic a s
  | Check.Choose { condition; chosen; otherwise } ->
      comparison a condition @ [ If_i64 (expr a chosen, expr a otherwise) ]

and comparison a (Check.Less (left, right)) =
  let less =
    match Check.signedness (Check.arithmetic_integer left) with Check.Unsigned -> I64_lt_u | Check.Signed -> I64_lt_s
  in
  arithmetic a left @ arithmetic a right @ [ less ]

let store a local value = expr a value @ [ Local_set (Check.Local.index local) ]

let step a = function
  | Check.Print_line e ->
      let routine =
        match Check.signedness (Check.expr_integer e) with Check.Unsigned -> Print_u64 | Check.Signed -> Print_i64
      in
      expr a e @ [ Call (Own routine) ]
  | Check.Assign { local; value } -> store a local value

let statement a = function
  | Check.Bind { local; init } -> store a local init
  | Check.Step s -> step a s
  | Check.While { condition; body } ->
      [ Loop (comparison a condition @ [ If (List.concat_map (step a) body @ [ Br 1 ]) ]) ]

let write fd =
  [ I32_const fd; I32_const iovec; I32_const 1l; I32_const written; Call (Host Fd_write); Drop ]

let print_i64 =
  let value = 0 in
  let at = 1 in
  let negative = 2 in
  let remainder = 3 in
  {
    locals = [ I32; I32; I64 ];
    code =
      [ Local_get value; I64_const 0L; I64_lt_s; Local_set negative;
        I32_const (Int32.pred digits_end); Local_tee at; I32_const 10l; I32_store8;
        Loop
          [ Local_get at; I32_const 1l; I32_sub; Local_tee at;
            Local_get value; I64_const 10L; I64_rem_s; Local_set remainder;
            I64_const 0L; Local_get remainder; I64_sub; Local_get remainder; Local_get negative; Select;
            I64_const 48L; I64_add; I32_wrap_i64; I32_store8;
            Local_get value; I64_const 10L; I64_div_s; Local_tee value;
            I64_const 0L; I64_ne; Br_if 0 ];
        Local_get negative;
        If [ Local_get at; I32_const 1l; I32_sub; Local_tee at; I32_const 45l; I32_store8 ];
        I32_const iovec; Local_get at; I32_store 0;
        I32_const iovec; I32_const digits_end; Local_get at; I32_sub; I32_store 4 ]
      @ write 1l;
  }

let print_u64 =
  let value = 0 in
  let at = 1 in
  {
    locals = [ I32 ];
    code =
      [ I32_const (Int32.pred digits_end); Local_tee at; I32_const 10l; I32_store8;
        Loop
          [ Local_get at; I32_const 1l; I32_sub; Local_tee at;
            Local_get value; I64_const 10L; I64_rem_u; I64_const 48L; I64_add; I32_wrap_i64; I32_store8;
            Local_get value; I64_const 10L; I64_div_u; Local_tee value;
            I64_const 0L; I64_ne; Br_if 0 ];
        I32_const iovec; Local_get at; I32_store 0;
        I32_const iovec; I32_const digits_end; Local_get at; I32_sub; I32_store 4 ]
      @ write 1l;
  }

let trap_routine messages trap =
  {
    locals = [];
    code =
      [ I32_const iovec; I32_const (message_offset messages trap); I32_store 0;
        I32_const iovec; I32_const (Int32.of_int (String.length (List.assoc trap messages))); I32_store 4 ]
      @ write 2l
      @ [ I32_const (Int32.of_int (Check.trap_status trap)); Call (Host Proc_exit) ];
  }

let kava_function f =
  let a = Check.function_locals f in
  {
    locals = scratch;
    code =
      [ Global_get Depth; I32_const 1l; I32_add; Global_set Depth;
        Global_get Depth; I32_const (Int32.of_int Check.depth_limit); I32_gt_s;
        If [ Call (Own (Trap Check.Call_too_deep)) ] ]
      @ expr a f.Check.returns
      @ [ Global_get Depth; I32_const 1l; I32_sub; Global_set Depth ];
  }

let lower ({ Check.functions; main } as checked) =
  let a = Check.main_locals checked in
  let messages = List.map (fun t -> (t, Check.trap_text t)) Check.traps in
  {
    main =
      { locals = List.init a (fun _ -> I64) @ scratch; code = List.concat_map (statement a) main };
    functions = List.map (fun f -> (Check.Func.index f.Check.id, kava_function f)) functions;
    print_i64;
    print_u64;
    trap_routines = List.map (fun (t, _) -> (t, trap_routine messages t)) messages;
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
type signature = Fd_write_type | Proc_exit_type | Nothing | One_i64 | One_i64_to_i64

let imports = [ Fd_write; Proc_exit ]
let globals = [ Depth ]
let signatures = [ Fd_write_type; Proc_exit_type; Nothing; One_i64; One_i64_to_i64 ]

let shape = function
  | Fd_write_type -> ([ I32; I32; I32; I32 ], [ I32 ])
  | Proc_exit_type -> ([ I32 ], [])
  | Nothing -> ([], [])
  | One_i64 -> ([ I64 ], [])
  | One_i64_to_i64 -> ([ I64 ], [ I64 ])

let import_name = function Fd_write -> "fd_write" | Proc_exit -> "proc_exit"
let import_signature = function Fd_write -> Fd_write_type | Proc_exit -> Proc_exit_type

let defined_signature = function
  | Start | Routine (Trap _) -> Nothing
  | Routine (Print_i64 | Print_u64) -> One_i64
  | Kava_function _ -> One_i64_to_i64

let position wanted items =
  let rec go i = function
    | [] -> failwith "wasm: an index of something the module never lists"
    | item :: rest -> if item = wanted then i else go (i + 1) rest
  in
  go 0 items

let type_index s = position s signatures

let rec instr index bytes =
  let byte n = Buffer.add_char bytes (Char.chr n) in
  let block kind body =
    byte kind;
    List.iter (instr index bytes) body
  in
  function
  | I32_const n ->
      byte 0x41;
      signed64 bytes (Int64.of_int32 n)
  | I64_const n ->
      byte 0x42;
      signed64 bytes n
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
      unsigned bytes (position g globals)
  | Global_set g ->
      byte 0x24;
      unsigned bytes (position g globals)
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
  | I64_ne -> byte 0x52
  | I64_rem_s -> byte 0x81
  | I64_div_s -> byte 0x7f
  | I64_div_u -> byte 0x80
  | I64_rem_u -> byte 0x82
  | I32_add -> byte 0x6a
  | I32_sub -> byte 0x6b
  | I32_gt_s -> byte 0x4a
  | I32_or -> byte 0x72
  | I32_and -> byte 0x71
  | I32_wrap_i64 -> byte 0xa7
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
  | If body ->
      byte 0x04;
      block 0x40 body;
      byte 0x0b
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

let function_body index bytes { locals; code } =
  let content = Buffer.create 64 in
  vector content locals (fun b t ->
      unsigned b 1;
      Buffer.add_char b (valtype t));
  List.iter (instr index content) code;
  Buffer.add_char content '\x0b';
  unsigned bytes (Buffer.length content);
  Buffer.add_buffer bytes content

let encode { main; functions; print_i64; print_u64; trap_routines; messages } =
  let defined =
    [ Start; Routine Print_i64; Routine Print_u64 ]
    @ List.map (fun (t, _) -> Routine (Trap t)) trap_routines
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
    | Routine Print_i64 -> print_i64
    | Routine Print_u64 -> print_u64
    | Routine (Trap t) -> List.assoc t trap_routines
    | Kava_function i -> List.assoc i functions
  in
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
      vector b defined (fun b d -> unsigned b (type_index (defined_signature d))));
  section out 5 (fun b ->
      unsigned b 1;
      Buffer.add_char b '\x00';
      unsigned b 1);
  section out 6 (fun b ->
      vector b globals (fun b Depth ->
          Buffer.add_char b (valtype I32);
          Buffer.add_char b '\x01';
          instr index b (I32_const 0l);
          Buffer.add_char b '\x0b'));
  section out 7 (fun b ->
      vector b [ ("_start", '\x00', defined_index Start); ("memory", '\x02', 0) ] (fun b (field, kind, i) ->
          name b field;
          Buffer.add_char b kind;
          unsigned b i));
  section out 10 (fun b -> vector b (List.map body defined) (function_body index));
  section out 11 (fun b ->
      unsigned b 1;
      Buffer.add_char b '\x00';
      instr index b (I32_const message_at);
      Buffer.add_char b '\x0b';
      name b (String.concat "" (List.map snd messages)));
  Buffer.contents out

let run checked = encode (lower checked)
