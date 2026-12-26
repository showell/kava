type reg = Rax | Rcx | Rdx | Rsi | Rdi
type routine = Print_i64 | Trap_overflow
type inner = Digit_loop
type slot = Slot of int

type instr =
  | Mov_imm of reg * Int64.t
  | Load of reg * slot
  | Store of slot * reg
  | Add of reg * reg
  | Sub of reg * reg
  | Test of reg * reg
  | Zero of reg
  | Div of reg
  | Dec of reg
  | Store_byte_dl of reg
  | Lea_stack of reg * int
  | Lea_message of reg
  | Sub_rsp of int
  | Add_rsp of int
  | Jo of routine
  | Jnz of inner
  | Here of inner
  | Call of routine
  | Ret
  | Syscall

type program = { main : instr list; print_i64 : instr list; trap_overflow : instr list }
type place = Routine of routine | Inner of inner | Message

let message = Check.trap_text Check.I64_overflow
let buffer_bytes = 32

let operand reg = function
  | Check.Constant n -> Mov_imm (reg, n)
  | Check.Read local -> Load (reg, Slot (Check.Local.index local))

let rec expr = function
  | Check.Operand o -> [ operand Rax o ]
  | Check.Add (left, right) -> expr left @ [ operand Rcx right; Add (Rax, Rcx); Jo Trap_overflow ]

let statement = function
  | Check.Bind { local; init } -> expr init @ [ Store (Slot (Check.Local.index local), Rax) ]
  | Check.Print_line e -> expr e @ [ Call Print_i64 ]

let exit_with code = [ Mov_imm (Rax, 60L); Mov_imm (Rdi, Int64.of_int code); Syscall ]

let lower checked =
  {
    main =
      [ Sub_rsp (8 * Check.local_count checked) ]
      @ List.concat_map statement checked
      @ exit_with 0;
    print_i64 =
      [ Sub_rsp buffer_bytes; Lea_stack (Rsi, buffer_bytes); Dec Rsi;
        Mov_imm (Rdx, 10L); Store_byte_dl Rsi; Mov_imm (Rcx, 10L); Mov_imm (Rdi, 48L);
        Here Digit_loop; Zero Rdx; Div Rcx; Add (Rdx, Rdi); Dec Rsi; Store_byte_dl Rsi;
        Test (Rax, Rax); Jnz Digit_loop;
        Lea_stack (Rdx, buffer_bytes); Sub (Rdx, Rsi);
        Mov_imm (Rax, 1L); Mov_imm (Rdi, 1L); Syscall; Add_rsp buffer_bytes; Ret ];
    trap_overflow =
      [ Mov_imm (Rax, 1L); Mov_imm (Rdi, 2L); Lea_message Rsi;
        Mov_imm (Rdx, Int64.of_int (String.length message)); Syscall ]
      @ exit_with (Check.trap_status Check.I64_overflow);
  }

let number = function Rax -> 0 | Rcx -> 1 | Rdx -> 2 | Rsi -> 6 | Rdi -> 7

let instruction locate start i =
  let b = Buffer.create 16 in
  let byte n = Buffer.add_char b (Char.chr n) in
  let int32 n = Buffer.add_int32_le b (Int32.of_int n) in
  let rex_w = 0x48 in
  let register_pair op dst src =
    byte rex_w;
    byte op;
    byte (0xc0 lor (number src lsl 3) lor number dst)
  in
  let stack_operand op reg disp =
    byte rex_w;
    byte op;
    byte (0x84 lor (number reg lsl 3));
    byte 0x24;
    int32 disp
  in
  let relative_to place =
    int32 0;
    Some (locate place)
  in
  let target =
    match i with
    | Mov_imm (reg, n) ->
        byte rex_w;
        byte (0xb8 lor number reg);
        Buffer.add_int64_le b n;
        None
    | Add (dst, src) ->
        register_pair 0x01 dst src;
        None
    | Sub (dst, src) ->
        register_pair 0x29 dst src;
        None
    | Test (x, y) ->
        register_pair 0x85 x y;
        None
    | Zero reg ->
        byte 0x31;
        byte (0xc0 lor (number reg lsl 3) lor number reg);
        None
    | Div reg ->
        byte rex_w;
        byte 0xf7;
        byte (0xf0 lor number reg);
        None
    | Dec reg ->
        byte rex_w;
        byte 0xff;
        byte (0xc8 lor number reg);
        None
    | Store_byte_dl reg ->
        byte 0x88;
        byte (0x10 lor number reg);
        None
    | Load (reg, Slot slot) ->
        stack_operand 0x8b reg (8 * slot);
        None
    | Store (Slot slot, reg) ->
        stack_operand 0x89 reg (8 * slot);
        None
    | Lea_stack (reg, disp) ->
        stack_operand 0x8d reg disp;
        None
    | Lea_message reg ->
        byte rex_w;
        byte 0x8d;
        byte (0x05 lor (number reg lsl 3));
        relative_to Message
    | Sub_rsp n ->
        byte rex_w;
        byte 0x81;
        byte 0xec;
        int32 n;
        None
    | Add_rsp n ->
        byte rex_w;
        byte 0x81;
        byte 0xc4;
        int32 n;
        None
    | Jo r ->
        byte 0x0f;
        byte 0x80;
        relative_to (Routine r)
    | Jnz label ->
        byte 0x0f;
        byte 0x85;
        relative_to (Inner label)
    | Call r ->
        byte 0xe8;
        relative_to (Routine r)
    | Here _ -> None
    | Ret ->
        byte 0xc3;
        None
    | Syscall ->
        byte 0x0f;
        byte 0x05;
        None
  in
  let bytes = Buffer.to_bytes b in
  let after = start + Bytes.length bytes in
  (match target with
  | Some at -> Bytes.set_int32_le bytes (Bytes.length bytes - 4) (Int32.of_int (at - after))
  | None -> ());
  Bytes.to_string bytes

let unplaced _ = 0
let size i = String.length (instruction unplaced 0 i)
let length instrs = List.fold_left (fun total i -> total + size i) 0 instrs

let inner_labels start instrs =
  let rec go at found = function
    | [] -> found
    | i :: rest ->
        let found =
          match i with
          | Here label -> (label, at) :: found
          | Mov_imm _ | Load _ | Store _ | Add _ | Sub _ | Test _ | Zero _ | Div _ | Dec _
          | Store_byte_dl _ | Lea_stack _ | Lea_message _ | Sub_rsp _ | Add_rsp _ | Jo _ | Jnz _
          | Call _ | Ret | Syscall ->
              found
        in
        go (at + size i) found rest
  in
  go start [] instrs

let base = 0x400000
let headers = 64 + 56

let encode { main; print_i64; trap_overflow } =
  let print_at = length main in
  let trap_at = print_at + length print_i64 in
  let message_at = trap_at + length trap_overflow in
  let code = Buffer.create 256 in
  let emit start instrs =
    let labels = inner_labels start instrs in
    let locate = function
      | Routine Print_i64 -> print_at
      | Routine Trap_overflow -> trap_at
      | Message -> message_at
      | Inner label -> List.assoc label labels
    in
    List.iter (fun i -> Buffer.add_string code (instruction locate (Buffer.length code) i)) instrs
  in
  emit 0 main;
  emit print_at print_i64;
  emit trap_at trap_overflow;
  Buffer.add_string code message;
  let total = headers + Buffer.length code in
  let elf = Buffer.create total in
  let u16 n = Buffer.add_uint16_le elf n in
  let u32 n = Buffer.add_int32_le elf (Int32.of_int n) in
  let u64 n = Buffer.add_int64_le elf (Int64.of_int n) in
  Buffer.add_string elf "\x7fELF\x02\x01\x01\x00\x00\x00\x00\x00\x00\x00\x00\x00";
  u16 2;
  u16 0x3e;
  u32 1;
  u64 (base + headers);
  u64 64;
  u64 0;
  u32 0;
  u16 64;
  u16 56;
  u16 1;
  u16 64;
  u16 0;
  u16 0;
  u32 1;
  u32 5;
  u64 0;
  u64 base;
  u64 base;
  u64 total;
  u64 total;
  u64 0x1000;
  Buffer.add_buffer elf code;
  Buffer.contents elf

let run checked = encode (lower checked)
