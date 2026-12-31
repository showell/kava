open Machine

let number = function
  | Rax -> 0
  | Rcx -> 1
  | Rdx -> 2
  | Rbx -> 3
  | Rsi -> 6
  | Rdi -> 7
  | R8 -> 8
  | R9 -> 9
  | R10 -> 10
  | R11 -> 11
  | R12 -> 12
  | R13 -> 13
  | R14 -> 14
  | R15 -> 15

let low reg = number reg land 7
let high reg = number reg lsr 3

type hardware_register = Stack_pointer | Frame_pointer | General of reg

let hardware_low = function Stack_pointer -> 4 | Frame_pointer -> 5 | General reg -> low reg
let hardware_high = function Stack_pointer | Frame_pointer -> 0 | General reg -> high reg


let condition_code = function
  | Always -> None
  | Overflow -> Some 0x80
  | Not_zero -> Some 0x85
  | Not_negative -> Some 0x89
  | Greater_or_equal -> Some 0x8d
  | Equal -> Some 0x84
  | Greater -> Some 0x8f
  | Less_or_equal -> Some 0x8e
  | Above -> Some 0x87
  | Below_or_equal -> Some 0x86
  | Below -> Some 0x82
  | Above_or_equal -> Some 0x83
  | Less -> Some 0x8c
  | Parity -> Some 0x8a

type displacement = No_displacement | Byte_displacement of Imm32.signed_byte | Four_byte_displacement of Imm32.t

type reach = Near | Short
type patch = No_patch | Rel32 of place | Rel8 of label

let hole_size = function No_patch -> 0 | Rel32 _ -> 4 | Rel8 _ -> 1

let rec instruction reach (i : machine) =
  let b = Buffer.create 16 in
  let byte n = Buffer.add_char b (Char.chr n) in
  let rex ~w ~r ~x ~base = 0x40 lor (w lsl 3) lor (r lsl 2) lor (x lsl 1) lor base in
  let wide ~r ~x ~base = byte (rex ~w:1 ~r ~x ~base) in
  let narrow ~r ~x ~base = if r lor x lor base <> 0 then byte (rex ~w:0 ~r ~x ~base) in
  let direct field rm = byte (0xc0 lor (field lsl 3) lor rm) in
  let xmm = function Xmm0 -> 0 | Xmm1 -> 1 | Xmm2 -> 2 | Xmm3 -> 3 | Xmm4 -> 4 | Xmm5 -> 5 | Xmm6 -> 6 | Xmm7 -> 7 in
  let register_pair prefix op dst src =
    prefix ~r:(high src) ~x:0 ~base:(high dst);
    byte op;
    direct (low src) (low dst)
  in
  let two_byte_pair op dst src =
    wide ~r:(high dst) ~x:0 ~base:(high src);
    byte 0x0f;
    byte op;
    direct (low dst) (low src)
  in
  let extended prefix op extension reg =
    prefix ~r:0 ~x:0 ~base:(high reg);
    byte op;
    direct extension (low reg)
  in
  let sized_immediate ~short ~long ~field ~rm n =
    match Imm32.signed_byte n with
    | Some k ->
        byte short;
        direct field rm;
        byte (Imm32.signed_byte_bits k)
    | None ->
        byte long;
        direct field rm;
        Buffer.add_int32_le b (Imm32.to_int32 n)
  in
  let immediate extension base n =
    wide ~r:0 ~x:0 ~base:(hardware_high base);
    sized_immediate ~short:0x83 ~long:0x81 ~field:extension ~rm:(hardware_low base) n
  in
  let stack_pointer_from_frame () =
    wide ~r:0 ~x:0 ~base:0;
    byte 0x89;
    direct (hardware_low Frame_pointer) (hardware_low Stack_pointer)
  in
  let frame_from_stack_pointer n =
    wide ~r:0 ~x:0 ~base:0;
    byte 0x89;
    direct (hardware_low Stack_pointer) (hardware_low Frame_pointer);
    immediate 5 Stack_pointer n
  in
  let front = ref None in
  let hole () =
    front := Some (Buffer.contents b);
    Buffer.clear b
  in
  let relative place =
    hole ();
    Rel32 place
  in
  let rm_index_byte = 4 and rm_displacement_only = 5 and first_rex_byte_register = 4 in
  let displacement_of base disp =
    if disp = 0 && hardware_low base <> rm_displacement_only then No_displacement
    else
      let d = imm disp in
      match Imm32.signed_byte d with Some k -> Byte_displacement k | None -> Four_byte_displacement d
  in
  let mod_bits = function No_displacement -> 0x00 | Byte_displacement _ -> 0x40 | Four_byte_displacement _ -> 0x80 in
  let displaced = function No_displacement -> () | Byte_displacement k -> byte (Imm32.signed_byte_bits k) | Four_byte_displacement d -> Buffer.add_int32_le b (Imm32.to_int32 d) in
  let based field base disp =
    let d = displacement_of base disp in
    byte (mod_bits d lor (field lsl 3) lor hardware_low base);
    if hardware_low base = rm_index_byte then byte 0x24;
    displaced d
  in
  let based_indexed field base index scaled =
    let d = displacement_of base 0 in
    byte (mod_bits d lor (field lsl 3) lor rm_index_byte);
    byte ((scaled lsl 6) lor (low index lsl 3) lor hardware_low base);
    displaced d
  in
  let byte_register_prefix ~r ~x ~base reg = if r lor x lor base <> 0 || low reg >= first_rex_byte_register then byte (rex ~w:0 ~r ~x ~base) in
  let slot_displacement (Slot s) = -8 * (s + 1) in
  let frame_operand op reg s =
    wide ~r:(high reg) ~x:0 ~base:0;
    byte op;
    based (low reg) Frame_pointer (slot_displacement s)
  in
  let xmm_frame_operand op x s =
    byte 0xf2;
    byte 0x0f;
    byte op;
    based (xmm x) Frame_pointer (slot_displacement s)
  in
  let limb op reg index =
    wide ~r:(high reg) ~x:(high index) ~base:0;
    byte op;
    based_indexed (low reg) Stack_pointer index (scale Eight)
  in
  let rip_relative op reg place =
    wide ~r:(high reg) ~x:0 ~base:0;
    byte op;
    byte (0x05 lor (low reg lsl 3));
    relative place
  in
  let stack_relative op reg disp =
    wide ~r:(high reg) ~x:0 ~base:0;
    byte op;
    based (low reg) Stack_pointer disp
  in
  let addressed op reg memory =
    let header base field_at =
      wide ~r:(high reg) ~x:0 ~base:(high base);
      byte op;
      based (low reg) (General base) field_at
    in
    match memory with
    | Length_at base -> header base length_at
    | Capacity_at base -> header base capacity_at
    | Elements_at base -> header base elements_at
  in
  let address_highs = function
    | Indexed { elements; index = By_register index } -> (high index, high elements)
    | Indexed { elements; index = By_constant _ } -> (0, high elements)
    | Static { array = _; at = _ } -> (0, 0)
  in
  let element_operand field address w =
    match address with
    | Indexed { elements = base; index = By_register index } ->
        based_indexed field (General base) index (scale w);
        No_patch
    | Indexed { elements = base; index = By_constant k } ->
        based field (General base) (Element_constant.displacement k (width_bytes w));
        No_patch
    | Static { array; at } ->
        byte (0x05 lor (field lsl 3));
        relative (Outside (Element_place { array; displacement = Element_constant.displacement at (width_bytes w) }))
  in
  let load_element into address load =
    let r = high into and x, bb = address_highs address in
    (match load with
    | Zero_extended_byte ->
        narrow ~r ~x ~base:bb;
        byte 0x0f;
        byte 0xb6
    | Zero_extended_four ->
        narrow ~r ~x ~base:bb;
        byte 0x8b
    | Sign_extended_four ->
        wide ~r ~x ~base:bb;
        byte 0x63
    | Eight_bytes ->
        wide ~r ~x ~base:bb;
        byte 0x8b);
    element_operand (low into) address (load_width load)
  in
  let store_element from address w =
    let r = high from and x, bb = address_highs address in
    (match w with
    | One ->
        byte_register_prefix ~r ~x ~base:bb from;
        byte 0x88
    | Four ->
        narrow ~r ~x ~base:bb;
        byte 0x89
    | Eight ->
        wide ~r ~x ~base:bb;
        byte 0x89);
    element_operand (low from) address w
  in
  let sse_pair prefix op a c =
    byte prefix;
    byte 0x0f;
    byte op;
    direct (xmm a) (xmm c)
  in
  let sse_with_register prefix op ~field ~rm ~r ~rm_high =
    byte prefix;
    wide ~r ~x:0 ~base:rm_high;
    byte 0x0f;
    byte op;
    direct field rm
  in
  let f64_element op x address =
    let index_bit, base_bit = address_highs address in
    byte 0xf2;
    narrow ~r:0 ~x:index_bit ~base:base_bit;
    byte 0x0f;
    byte op;
    element_operand (xmm x) address Eight
  in
  let short_code condition = match condition_code condition with Some code -> code - 0x10 | None -> 0xeb in
  let short_jump_length = 2 in
  let jump condition place =
    (match condition_code condition with
    | None -> byte 0xe9
    | Some code ->
        byte 0x0f;
        byte code);
    relative place
  in
  let inner_jump condition label =
    match reach with
    | Near -> jump condition (Inner label)
    | Short ->
        byte (short_code condition);
        hole ();
        Rel8 label
  in
  let inner_jump_length condition label =
    let before, patch, after = instruction reach (Jump (condition, label)) in
    String.length before + hole_size patch + String.length after
  in
  let patch =
    match i with
    | Mov_imm (reg, n) ->
        (if Int64.compare n 0L >= 0 && Int64.compare n 0xFFFFFFFFL <= 0 then (
           narrow ~r:0 ~x:0 ~base:(high reg);
           byte (0xb8 lor low reg);
           Buffer.add_int32_le b (Int64.to_int32 n))
         else
           match Imm32.of_bits n with
           | Some k ->
               wide ~r:0 ~x:0 ~base:(high reg);
               byte 0xc7;
               direct 0 (low reg);
               Buffer.add_int32_le b (Imm32.to_int32 k)
           | None ->
               wide ~r:0 ~x:0 ~base:(high reg);
               byte (0xb8 lor low reg);
               Buffer.add_int64_le b n);
        No_patch
    | Mov (dst, src) ->
        register_pair wide 0x89 dst src;
        No_patch
    | Load (reg, s) ->
        frame_operand 0x8b reg s;
        No_patch
    | Store (s, reg) ->
        frame_operand 0x89 reg s;
        No_patch
    | Load_xmm (x, s) ->
        xmm_frame_operand 0x10 x s;
        No_patch
    | Store_xmm (s, x) ->
        xmm_frame_operand 0x11 x s;
        No_patch
    | Movsd (a, c) ->
        sse_pair 0xf2 0x10 a c;
        No_patch
    | Load_argument (reg, k) ->
        frame_operand 0x8b reg (argument_at k);
        No_patch
    | Add (dst, src) ->
        register_pair wide 0x01 dst src;
        No_patch
    | Sub (dst, src) ->
        register_pair wide 0x29 dst src;
        No_patch
    | Imul (dst, src) ->
        two_byte_pair 0xaf dst src;
        No_patch
    | Add32 (dst, src) ->
        register_pair narrow 0x01 dst src;
        No_patch
    | Sub32 (dst, src) ->
        register_pair narrow 0x29 dst src;
        No_patch
    | Mul32 reg ->
        extended narrow 0xf7 4 reg;
        No_patch
    | Cmov (condition, dst, src) ->
        (match condition_code condition with None -> register_pair wide 0x89 dst src | Some code -> two_byte_pair (code - 0x40) dst src);
        No_patch
    | Imul_imm (reg, n) ->
        wide ~r:(high reg) ~x:0 ~base:(high reg);
        sized_immediate ~short:0x6b ~long:0x69 ~field:(low reg) ~rm:(low reg) n;
        No_patch
    | Add_imm (reg, n) ->
        immediate 0 (General reg) n;
        No_patch
    | Sub_imm (reg, n) ->
        immediate 5 (General reg) n;
        No_patch
    | And_imm (reg, n) ->
        immediate 4 (General reg) n;
        No_patch
    | Cmp (x, y) ->
        register_pair wide 0x39 x y;
        No_patch
    | Cmp_imm (reg, n) ->
        immediate 7 (General reg) n;
        No_patch
    | Test (x, y) ->
        register_pair wide 0x85 x y;
        No_patch
    | Zero reg ->
        register_pair narrow 0x31 reg reg;
        No_patch
    | Inc reg ->
        extended wide 0xff 0 reg;
        No_patch
    | Dec reg ->
        extended wide 0xff 1 reg;
        No_patch
    | Neg reg ->
        extended wide 0xf7 3 reg;
        No_patch
    | Cqo ->
        byte 0x48;
        byte 0x99;
        No_patch
    | Idiv reg ->
        extended wide 0xf7 7 reg;
        No_patch
    | Mul reg ->
        extended wide 0xf7 4 reg;
        No_patch
    | Div reg ->
        extended wide 0xf7 6 reg;
        No_patch
    | Push reg ->
        narrow ~r:0 ~x:0 ~base:(high reg);
        byte (0x50 lor low reg);
        No_patch
    | Pop reg ->
        narrow ~r:0 ~x:0 ~base:(high reg);
        byte (0x58 lor low reg);
        No_patch
    | Load_stack (reg, disp) ->
        stack_relative 0x8b reg disp;
        No_patch
    | Lea_stack (reg, disp) ->
        stack_relative 0x8d reg disp;
        No_patch
    | Lea_message (reg, text) -> rip_relative 0x8d reg (Outside (Message text))
    | Load_global (reg, g) -> rip_relative 0x8b reg (Outside (Global_slot g))
    | Store_global (g, reg) -> rip_relative 0x89 reg (Outside (Global_slot g))
    | Lea_array (reg, k) -> rip_relative 0x8d reg (Outside (Array_place k))
    | Lea_elements (reg, k) -> rip_relative 0x8d reg (Outside (Element_place { array = k; displacement = 0 }))
    | Load_memory (reg, memory) ->
        addressed 0x8b reg memory;
        No_patch
    | Store_memory (memory, reg) ->
        addressed 0x89 reg memory;
        No_patch
    | Cmp_memory (reg, memory) ->
        addressed 0x3b reg memory;
        No_patch
    | Load_element { into; address; load } -> load_element into address load
    | Store_element { address; from; width = w } -> store_element from address w
    | Load_f64_element { into; address } -> f64_element 0x10 into address
    | Store_f64_element { address; from } -> f64_element 0x11 from address
    | Jump (condition, label) -> inner_jump condition label
    | Jump_equality (Ordered_equal, label) ->
        byte (short_code Parity);
        byte (inner_jump_length Equal label);
        inner_jump Equal label
    | Jump_equality (Unordered_or_unequal, label) ->
        byte (short_code Parity);
        byte short_jump_length;
        byte (short_code Equal);
        byte (inner_jump_length Always label);
        inner_jump Always label
    | Movq_to_xmm (x, reg) ->
        sse_with_register 0x66 0x6e ~field:(xmm x) ~rm:(low reg) ~r:0 ~rm_high:(high reg);
        No_patch
    | Movq_from_xmm (reg, x) ->
        sse_with_register 0x66 0x7e ~field:(xmm x) ~rm:(low reg) ~r:0 ~rm_high:(high reg);
        No_patch
    | Addsd (a, c) ->
        sse_pair 0xf2 0x58 a c;
        No_patch
    | Subsd (a, c) ->
        sse_pair 0xf2 0x5c a c;
        No_patch
    | Mulsd (a, c) ->
        sse_pair 0xf2 0x59 a c;
        No_patch
    | Divsd (a, c) ->
        sse_pair 0xf2 0x5e a c;
        No_patch
    | Sqrtsd (a, c) ->
        sse_pair 0xf2 0x51 a c;
        No_patch
    | Ucomisd (a, c) ->
        sse_pair 0x66 0x2e a c;
        No_patch
    | Cvtsi2sd (x, reg) ->
        sse_with_register 0xf2 0x2a ~field:(xmm x) ~rm:(low reg) ~r:0 ~rm_high:(high reg);
        No_patch
    | Roundsd (a, c) ->
        byte 0x66;
        byte 0x0f;
        byte 0x3a;
        byte 0x0b;
        direct (xmm a) (xmm c);
        byte 0x00;
        No_patch
    | Cvttsd2si (reg, x) ->
        sse_with_register 0xf2 0x2c ~field:(low reg) ~rm:(xmm x) ~r:(high reg) ~rm_high:0;
        No_patch
    | Shr_imm (reg, n) ->
        extended wide 0xc1 5 reg;
        byte n;
        No_patch
    | Or (dst, src) ->
        register_pair wide 0x09 dst src;
        No_patch
    | Xor (dst, src) ->
        register_pair wide 0x31 dst src;
        No_patch
    | And (dst, src) ->
        register_pair wide 0x21 dst src;
        No_patch
    | Store_stack (disp, reg) ->
        stack_relative 0x89 reg disp;
        No_patch
    | Load_limb (reg, index) ->
        limb 0x8b reg index;
        No_patch
    | Store_limb (index, reg) ->
        limb 0x89 reg index;
        No_patch
    | Load_byte (reg, base, disp) ->
        narrow ~r:(high reg) ~x:0 ~base:(high base);
        byte 0x0f;
        byte 0xb6;
        based (low reg) (General base) disp;
        No_patch
    | Store_byte (base, disp, reg) ->
        byte_register_prefix ~r:(high reg) ~x:0 ~base:(high base) reg;
        byte 0x88;
        based (low reg) (General base) disp;
        No_patch
    | Trap_if (condition, trap) -> jump condition (Outside (Callee (Routine (Trap trap))))
    | Call callee ->
        byte 0xe8;
        relative (Outside (Callee callee))
    | Grow_stack n ->
        immediate 5 Stack_pointer (Stack_bytes.imm n);
        No_patch
    | Shrink_stack n ->
        immediate 0 Stack_pointer (Stack_bytes.imm n);
        No_patch
    | Enter_frame n ->
        byte (0x50 lor hardware_low Frame_pointer);
        frame_from_stack_pointer (Stack_bytes.imm n);
        No_patch
    | Enter_main_frame n ->
        frame_from_stack_pointer (Stack_bytes.imm n);
        No_patch
    | Leave_frame ->
        stack_pointer_from_frame ();
        byte (0x58 lor hardware_low Frame_pointer);
        No_patch
    | Ret ->
        byte 0xc3;
        No_patch
    | Syscall ->
        byte 0x0f;
        byte 0x05;
        No_patch
  in
  match !front with Some before -> (before, patch, Buffer.contents b) | None -> (Buffer.contents b, patch, "")
