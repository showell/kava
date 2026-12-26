type valtype = I32 | I64
type import = Fd_write | Proc_exit
type routine = Print_i64 | Trap_overflow
type func = Host of import | Own of routine

type instr =
  | I32_const of Int32.t
  | I64_const of Int64.t
  | Local_get of int
  | Local_set of int
  | Local_tee of int
  | I64_add
  | I64_xor
  | I64_and
  | I64_lt_s
  | I64_ne
  | I64_rem_u
  | I64_div_u
  | I32_sub
  | I32_wrap_i64
  | I32_store of int
  | I32_store8
  | Call of func
  | Drop
  | If of instr list
  | Loop of instr list
  | Br_if of int

type body = { locals : valtype list; code : instr list }
type wasm_module = { main : body; print_i64 : body; trap_overflow : body }

let iovec = 0l
let written = 8l
let message_at = 48l
let digits_end = message_at
let message = Check.trap_text Check.I64_overflow

let operand = function
  | Check.Constant n -> [ I64_const n ]
  | Check.Read local -> [ Local_get (Check.Local.index local) ]

let lower checked =
  let a = Check.local_count checked in
  let b = a + 1 in
  let sum = a + 2 in
  let checked_add =
    [ Local_set b; Local_set a; Local_get a; Local_get b; I64_add; Local_set sum;
      Local_get a; Local_get sum; I64_xor; Local_get b; Local_get sum; I64_xor; I64_and;
      I64_const 0L; I64_lt_s; If [ Call (Own Trap_overflow) ]; Local_get sum ]
  in
  let rec expr = function
    | Check.Operand o -> operand o
    | Check.Add (left, right) -> expr left @ operand right @ checked_add
  in
  let statement = function
    | Check.Bind { local; init } -> expr init @ [ Local_set (Check.Local.index local) ]
    | Check.Print_line e -> expr e @ [ Call (Own Print_i64) ]
  in
  let value = 0 in
  let at = 1 in
  let write fd =
    [ I32_const fd; I32_const iovec; I32_const 1l; I32_const written; Call (Host Fd_write); Drop ]
  in
  {
    main =
      { locals = List.init (sum + 1) (fun _ -> I64); code = List.concat_map statement checked };
    print_i64 =
      {
        locals = [ I32 ];
        code =
          [ I32_const (Int32.pred digits_end); Local_tee at; I32_const 10l; I32_store8;
            Loop
              [ Local_get at; I32_const 1l; I32_sub; Local_tee at;
                Local_get value; I64_const 10L; I64_rem_u; I64_const 48L; I64_add; I32_wrap_i64;
                I32_store8;
                Local_get value; I64_const 10L; I64_div_u; Local_tee value;
                I64_const 0L; I64_ne; Br_if 0 ];
            I32_const iovec; Local_get at; I32_store 0;
            I32_const iovec; I32_const digits_end; Local_get at; I32_sub; I32_store 4 ]
          @ write 1l;
      };
    trap_overflow =
      {
        locals = [];
        code =
          [ I32_const iovec; I32_const message_at; I32_store 0;
            I32_const iovec; I32_const (Int32.of_int (String.length message)); I32_store 4 ]
          @ write 2l
          @ [ I32_const (Int32.of_int (Check.trap_status Check.I64_overflow)); Call (Host Proc_exit) ];
      };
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

type defined = Start | Routine of routine
type signature = Fd_write_type | Proc_exit_type | Nothing | One_i64

let imports = [ Fd_write; Proc_exit ]
let defined = [ Start; Routine Print_i64; Routine Trap_overflow ]
let signatures = [ Fd_write_type; Proc_exit_type; Nothing; One_i64 ]

let shape = function
  | Fd_write_type -> ([ I32; I32; I32; I32 ], [ I32 ])
  | Proc_exit_type -> ([ I32 ], [])
  | Nothing -> ([], [])
  | One_i64 -> ([ I64 ], [])

let import_name = function Fd_write -> "fd_write" | Proc_exit -> "proc_exit"
let import_signature = function Fd_write -> Fd_write_type | Proc_exit -> Proc_exit_type

let defined_signature = function
  | Start | Routine Trap_overflow -> Nothing
  | Routine Print_i64 -> One_i64

let position wanted items =
  let rec go i = function
    | [] -> failwith "wasm: an index of something the module never lists"
    | item :: rest -> if item = wanted then i else go (i + 1) rest
  in
  go 0 items

let type_index s = position s signatures
let defined_index d = List.length imports + position d defined

let func_index = function
  | Host i -> position i imports
  | Own r -> defined_index (Routine r)

let rec instr bytes =
  let byte n = Buffer.add_char bytes (Char.chr n) in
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
  | I64_add -> byte 0x7c
  | I64_xor -> byte 0x85
  | I64_and -> byte 0x83
  | I64_lt_s -> byte 0x53
  | I64_ne -> byte 0x52
  | I64_rem_u -> byte 0x82
  | I64_div_u -> byte 0x80
  | I32_sub -> byte 0x6b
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
      unsigned bytes (func_index f)
  | Drop -> byte 0x1a
  | If body ->
      byte 0x04;
      byte 0x40;
      List.iter (instr bytes) body;
      byte 0x0b
  | Loop body ->
      byte 0x03;
      byte 0x40;
      List.iter (instr bytes) body;
      byte 0x0b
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

let function_body bytes { locals; code } =
  let content = Buffer.create 64 in
  vector content locals (fun b t ->
      unsigned b 1;
      Buffer.add_char b (valtype t));
  List.iter (instr content) code;
  Buffer.add_char content '\x0b';
  unsigned bytes (Buffer.length content);
  Buffer.add_buffer bytes content

let encode { main; print_i64; trap_overflow } =
  let body = function
    | Start -> main
    | Routine Print_i64 -> print_i64
    | Routine Trap_overflow -> trap_overflow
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
  section out 7 (fun b ->
      vector b [ ("_start", '\x00', defined_index Start); ("memory", '\x02', 0) ] (fun b (field, kind, index) ->
          name b field;
          Buffer.add_char b kind;
          unsigned b index));
  section out 10 (fun b -> vector b (List.map body defined) function_body);
  section out 11 (fun b ->
      unsigned b 1;
      Buffer.add_char b '\x00';
      instr b (I32_const message_at);
      Buffer.add_char b '\x0b';
      name b message);
  Buffer.contents out

let run checked = encode (lower checked)
