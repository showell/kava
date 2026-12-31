module Imm32 : sig
  type t

  val of_int : int -> t
  val of_bits : Int64.t -> t option
  val to_int32 : t -> Int32.t
  type signed_byte

  val signed_byte : t -> signed_byte option
  val signed_byte_bits : signed_byte -> int
end = struct
  type t = Int32.t
  type signed_byte = int

  let of_bits bits = if Int64.compare bits (-2147483648L) >= 0 && Int64.compare bits 2147483647L <= 0 then Some (Int64.to_int32 bits) else None
  let of_int n = match of_bits (Int64.of_int n) with Some n -> n | None -> invalid_arg "Imm32.of_int: not a 32-bit immediate"
  let to_int32 n = n
  let signed_byte n = if Int32.compare n (-128l) >= 0 && Int32.compare n 127l <= 0 then Some (Int32.to_int n) else None
  let signed_byte_bits k = k land 0xff
end

let imm = Imm32.of_int

module Stack_bytes : sig
  type t

  val of_int : int -> t
  val imm : t -> Imm32.t
end = struct
  type t = Imm32.t

  let of_int n = if n < 0 then invalid_arg "Stack_bytes.of_int: a negative size" else imm n
  let imm n = n
end

module Element_constant : sig
  type t

  val of_bits : Int64.t -> t option
  val displacement : t -> int -> int
end = struct
  type t = int

  let of_bits bits = if Int64.compare bits 0L >= 0 && Int64.compare bits (Int64.of_int (0x7FFFFFFF / 8)) <= 0 then Some (Int64.to_int bits) else None
  let displacement k bytes = k * bytes
end


type reg = Rax | Rcx | Rdx | Rbx | Rsi | Rdi | R8 | R9 | R10 | R11 | R12 | R13 | R14 | R15
type channel = Out of Vocabulary.ending | Diagnostic
type stream = Stdout | Stderr
type width = One | Four | Eight
type room = { width : width; slots : int }
type routine =
  | Digits of (Vocabulary.signedness * channel)
  | Trap of Vocabulary.trap
  | Array_push of width
  | F64_text
  | Print_f64 of channel
  | Write_text of stream
  | Expect_failed
type callee = Routine of routine | Defined of int
type label =
  | Digit_loop
  | Digit_positive
  | Positive
  | Push_room
  | Copying_elements
  | Otherwise of int
  | Joined of int
  | Loop_top of int
  | Loop_exit of int
  | Divides of int
  | Divided of int
  | Passed of int
  | Held_true of int
  | Unhalved of int
  | Converted of int
  | Printed of printing
  | Fallthrough of int
  | Prologue
  | Epilogue
and printing =
  | Finite
  | Not_a_number
  | Infinite
  | Positive_value
  | Nonzero
  | Normal
  | Scaled
  | Doubling
  | Factor_chosen
  | Scale_loop
  | Limb_loop
  | Limb_done
  | Scale_done
  | Digit_limb
  | Digit_byte
  | Digits_done
  | Padding
  | Leading
  | Led
  | Sticky
  | Sticky_done
  | Round_up
  | Carry
  | Carried
  | Rounded
  | Copying
  | Exponent_positive
  | Exponent_signed
  | Small_exponent
  | Finished
type condition =
  | Always
  | Overflow
  | Equal
  | Not_zero
  | Not_negative
  | Greater_or_equal
  | Greater
  | Less
  | Below
  | Above_or_equal
  | Less_or_equal
  | Above
  | Below_or_equal
  | Parity
type equality = Ordered_equal | Unordered_or_unequal
type xmm = Xmm0 | Xmm1 | Xmm2 | Xmm3 | Xmm4 | Xmm5 | Xmm6 | Xmm7
type load = Zero_extended_byte | Zero_extended_four | Sign_extended_four | Eight_bytes

type slot = Slot of int
type integer_slot = Spill of int | Argument of int
type frame = { spills : int; float_spills : int; saved : int }

let argument_at k = Slot (-3 - k)
let integer_at = function Spill k -> Slot k | Argument k -> argument_at k
let float_at frame k = Slot (frame.spills + k)
let saved_at frame j = Slot (frame.spills + frame.float_spills + j)
let frame_bytes frame = 8 * (frame.spills + frame.float_spills + frame.saved)
type global_slot = Global of int | Heap_used
type 'r memory = Length_at of 'r | Capacity_at of 'r | Elements_at of 'r
type 'r element_index = By_register of 'r | By_constant of Element_constant.t
type 'r element_address = Indexed of { elements : 'r; index : 'r element_index } | Static of { array : int; at : Element_constant.t }

type ('r, 'x) instr =
  | Mov_imm of 'r * Int64.t
  | Mov of 'r * 'r
  | Load of 'r * slot
  | Load_argument of 'r * int
  | Store of slot * 'r
  | Load_xmm of 'x * slot
  | Store_xmm of slot * 'x
  | Movsd of 'x * 'x
  | Load_global of 'r * global_slot
  | Store_global of global_slot * 'r
  | Lea_array of 'r * int
  | Lea_elements of 'r * int
  | Load_memory of 'r * 'r memory
  | Store_memory of 'r memory * 'r
  | Cmp_memory of 'r * 'r memory
  | Load_element of { into : 'r; address : 'r element_address; load : load }
  | Store_element of { address : 'r element_address; from : 'r; width : width }
  | Load_f64_element of { into : 'x; address : 'r element_address }
  | Store_f64_element of { address : 'r element_address; from : 'x }
  | Add of 'r * 'r
  | Sub of 'r * 'r
  | Imul of 'r * 'r
  | Imul_imm of 'r * Imm32.t
  | Cmov of condition * 'r * 'r
  | Add32 of 'r * 'r
  | Sub32 of 'r * 'r
  | Mul32 of 'r
  | Add_imm of 'r * Imm32.t
  | Sub_imm of 'r * Imm32.t
  | And_imm of 'r * Imm32.t
  | Cmp of 'r * 'r
  | Cmp_imm of 'r * Imm32.t
  | Test of 'r * 'r
  | Zero of 'r
  | Inc of 'r
  | Dec of 'r
  | Neg of 'r
  | Cqo
  | Idiv of 'r
  | Mul of 'r
  | Div of 'r
  | Push of 'r
  | Pop of 'r
  | Lea_stack of 'r * int
  | Load_stack of 'r * int
  | Lea_message of 'r * string
  | Jump of condition * label
  | Jump_equality of equality * label
  | Trap_if of condition * Vocabulary.trap
  | Movq_to_xmm of 'x * 'r
  | Movq_from_xmm of 'r * 'x
  | Addsd of 'x * 'x
  | Subsd of 'x * 'x
  | Mulsd of 'x * 'x
  | Divsd of 'x * 'x
  | Sqrtsd of 'x * 'x
  | Ucomisd of 'x * 'x
  | Cvtsi2sd of 'x * 'r
  | Roundsd of 'x * 'x
  | Cvttsd2si of 'r * 'x
  | Shr_imm of 'r * int
  | Or of 'r * 'r
  | Xor of 'r * 'r
  | And of 'r * 'r
  | Store_stack of int * 'r
  | Load_limb of 'r * 'r
  | Store_limb of 'r * 'r
  | Load_byte of 'r * 'r * int
  | Store_byte of 'r * int * 'r
  | Grow_stack of Stack_bytes.t
  | Shrink_stack of Stack_bytes.t
  | Enter_frame of Stack_bytes.t
  | Enter_main_frame of Stack_bytes.t
  | Leave_frame
  | Call of callee
  | Ret
  | Syscall

type known = Constant of Int64.t | Inline_elements of int
type integer_virtual = Integer_temporary of int | Integer_variable of int
type float_virtual = Float_temporary of int | Float_variable of int
type fixed = Fixed_rax | Fixed_rcx | Fixed_rdx
type virtual_register = Fixed of fixed | Virtual of integer_virtual

let fixed_reg = function Fixed_rax -> Rax | Fixed_rcx -> Rcx | Fixed_rdx -> Rdx
type selected = (virtual_register, float_virtual) instr
type machine = (reg, xmm) instr
type ('r, 'x) step = Op of ('r, 'x) instr | Mark of label

let ops instrs = List.map (fun i -> Op i) instrs
let marking label instrs = Mark label :: ops instrs

type selected_step = (virtual_register, float_virtual) step
type machine_step = (reg, xmm) step

let index_mapped f = function By_register r -> By_register (f r) | By_constant k -> By_constant k
let index_reads = function By_register r -> [ r ] | By_constant _ -> []

let address_mapped f = function
  | Indexed { elements; index } -> Indexed { elements = f elements; index = index_mapped f index }
  | Static { array; at } -> Static { array; at }

let address_reads = function Indexed { elements; index } -> elements :: index_reads index | Static { array = _; at = _ } -> []

type entry = Main | Entry of callee
type outside = Callee of callee | Message of string | Global_slot of global_slot | Array_place of int | Element_place of { array : int; displacement : int }
type place = Inner of label | Outside of outside

let buffer_bytes = 32
let length_at = 0
let capacity_at = 8
let elements_at = 16
let header_bytes = 24
let brk = 12L

let reserved length = max 1 length
let width = function Vocabulary.U8 -> One | Vocabulary.U32 | Vocabulary.I32 -> Four | Vocabulary.U64 | Vocabulary.I64 -> Eight
let widths = Vocabulary.listed (function One -> Some Four | Four -> Some Eight | Eight -> None) One
let width_bytes = function One -> 1 | Four -> 4 | Eight -> 8
let scale = function One -> 0b00 | Four -> 0b10 | Eight -> 0b11
let width_load = function One -> Zero_extended_byte | Four -> Zero_extended_four | Eight -> Eight_bytes
let load_width = function Zero_extended_byte -> One | Zero_extended_four | Sign_extended_four -> Four | Eight_bytes -> Eight

let integer_load = function
  | Vocabulary.U8 -> Zero_extended_byte
  | Vocabulary.U32 -> Zero_extended_four
  | Vocabulary.I32 -> Sign_extended_four
  | Vocabulary.U64 | Vocabulary.I64 -> Eight_bytes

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

let scalar_load : type k. k Vocabulary.scalar -> load = function
  | Vocabulary.Integer_scalar integer -> integer_load integer
  | Vocabulary.F64_scalar -> Eight_bytes

let memory_mapped f = function Length_at r -> Length_at (f r) | Capacity_at r -> Capacity_at (f r) | Elements_at r -> Elements_at (f r)
let memory_base = function Length_at base | Capacity_at base | Elements_at base -> base

let mapped f g = function
  | Mov_imm (r, n) -> Mov_imm (f r, n)
  | Mov (d, s) -> Mov (f d, f s)
  | Load (r, s) -> Load (f r, s)
  | Load_argument (r, k) -> Load_argument (f r, k)
  | Store (s, r) -> Store (s, f r)
  | Load_xmm (x, s) -> Load_xmm (g x, s)
  | Store_xmm (s, x) -> Store_xmm (s, g x)
  | Movsd (a, c) -> Movsd (g a, g c)
  | Load_global (r, k) -> Load_global (f r, k)
  | Store_global (k, r) -> Store_global (k, f r)
  | Lea_array (r, k) -> Lea_array (f r, k)
  | Lea_elements (r, k) -> Lea_elements (f r, k)
  | Load_memory (r, m) -> Load_memory (f r, memory_mapped f m)
  | Store_memory (m, r) -> Store_memory (memory_mapped f m, f r)
  | Cmp_memory (r, m) -> Cmp_memory (f r, memory_mapped f m)
  | Load_element { into; address; load } -> Load_element { into = f into; address = address_mapped f address; load }
  | Store_element { address; from; width } -> Store_element { address = address_mapped f address; from = f from; width }
  | Load_f64_element { into; address } -> Load_f64_element { into = g into; address = address_mapped f address }
  | Store_f64_element { address; from } -> Store_f64_element { address = address_mapped f address; from = g from }
  | Add (d, s) -> Add (f d, f s)
  | Sub (d, s) -> Sub (f d, f s)
  | Imul (d, s) -> Imul (f d, f s)
  | Imul_imm (r, n) -> Imul_imm (f r, n)
  | Cmov (c, d, s) -> Cmov (c, f d, f s)
  | Add32 (d, s) -> Add32 (f d, f s)
  | Sub32 (d, s) -> Sub32 (f d, f s)
  | Mul32 r -> Mul32 (f r)
  | Add_imm (r, n) -> Add_imm (f r, n)
  | Sub_imm (r, n) -> Sub_imm (f r, n)
  | And_imm (r, n) -> And_imm (f r, n)
  | Cmp (x, y) -> Cmp (f x, f y)
  | Cmp_imm (r, n) -> Cmp_imm (f r, n)
  | Test (x, y) -> Test (f x, f y)
  | Zero r -> Zero (f r)
  | Inc r -> Inc (f r)
  | Dec r -> Dec (f r)
  | Neg r -> Neg (f r)
  | Cqo -> Cqo
  | Idiv r -> Idiv (f r)
  | Mul r -> Mul (f r)
  | Div r -> Div (f r)
  | Push r -> Push (f r)
  | Pop r -> Pop (f r)
  | Lea_stack (r, d) -> Lea_stack (f r, d)
  | Load_stack (r, d) -> Load_stack (f r, d)
  | Lea_message (r, t) -> Lea_message (f r, t)
  | Jump (c, l) -> Jump (c, l)
  | Jump_equality (e, l) -> Jump_equality (e, l)
  | Trap_if (c, t) -> Trap_if (c, t)
  | Movq_to_xmm (x, r) -> Movq_to_xmm (g x, f r)
  | Movq_from_xmm (r, x) -> Movq_from_xmm (f r, g x)
  | Addsd (a, c) -> Addsd (g a, g c)
  | Subsd (a, c) -> Subsd (g a, g c)
  | Mulsd (a, c) -> Mulsd (g a, g c)
  | Divsd (a, c) -> Divsd (g a, g c)
  | Sqrtsd (a, c) -> Sqrtsd (g a, g c)
  | Ucomisd (a, c) -> Ucomisd (g a, g c)
  | Cvtsi2sd (x, r) -> Cvtsi2sd (g x, f r)
  | Roundsd (a, c) -> Roundsd (g a, g c)
  | Cvttsd2si (r, x) -> Cvttsd2si (f r, g x)
  | Shr_imm (r, n) -> Shr_imm (f r, n)
  | Or (d, s) -> Or (f d, f s)
  | Xor (d, s) -> Xor (f d, f s)
  | And (d, s) -> And (f d, f s)
  | Store_stack (d, r) -> Store_stack (d, f r)
  | Load_limb (r, i) -> Load_limb (f r, f i)
  | Store_limb (i, r) -> Store_limb (f i, f r)
  | Load_byte (r, b, d) -> Load_byte (f r, f b, d)
  | Store_byte (b, d, r) -> Store_byte (f b, d, f r)
  | Grow_stack n -> Grow_stack n
  | Shrink_stack n -> Shrink_stack n
  | Enter_frame n -> Enter_frame n
  | Enter_main_frame n -> Enter_main_frame n
  | Leave_frame -> Leave_frame
  | Call c -> Call c
  | Ret -> Ret
  | Syscall -> Syscall

let step_mapped f g = function Op i -> Op (mapped f g i) | Mark l -> Mark l

type ('r, 'x) uses = { reads : 'r list; writes : 'r list; float_reads : 'x list; float_writes : 'x list }

let reading reads = { reads; writes = []; float_reads = []; float_writes = [] }
let writing writes = { reads = []; writes; float_reads = []; float_writes = [] }
let updating r = { reads = [ r ]; writes = [ r ]; float_reads = []; float_writes = [] }
let untouched = { reads = []; writes = []; float_reads = []; float_writes = [] }

let uses = function
  | Mov_imm (r, _) | Load (r, _) | Load_argument (r, _) | Load_global (r, _) | Lea_array (r, _) | Lea_elements (r, _) | Zero r | Pop r | Lea_stack (r, _) | Load_stack (r, _)
  | Lea_message (r, _) ->
      writing [ r ]
  | Mov (d, s) -> { (reading [ s ]) with writes = [ d ] }
  | Store (_, r) | Store_global (_, r) | Push r | Store_stack (_, r) | Cmp_imm (r, _) | Mul32 r | Mul r | Idiv r | Div r -> reading [ r ]
  | Load_xmm (x, _) -> { untouched with float_writes = [ x ] }
  | Store_xmm (_, x) -> { untouched with float_reads = [ x ] }
  | Movsd (a, c) | Sqrtsd (a, c) | Roundsd (a, c) -> { untouched with float_reads = [ c ]; float_writes = [ a ] }
  | Load_memory (r, m) -> { (reading [ memory_base m ]) with writes = [ r ] }
  | Store_memory (m, r) | Cmp_memory (r, m) -> reading [ memory_base m; r ]
  | Load_element { into; address; load = _ } -> { (reading (address_reads address)) with writes = [ into ] }
  | Store_element { address; from; width = _ } -> reading (address_reads address @ [ from ])
  | Load_f64_element { into; address } -> { (reading (address_reads address)) with float_writes = [ into ] }
  | Store_f64_element { address; from } -> { (reading (address_reads address)) with float_reads = [ from ] }
  | Add (d, s) | Sub (d, s) | Imul (d, s) | Or (d, s) | Xor (d, s) | And (d, s) | Add32 (d, s) | Sub32 (d, s) | Cmov (_, d, s) ->
      { (reading [ d; s ]) with writes = [ d ] }
  | Imul_imm (r, _) | Add_imm (r, _) | Sub_imm (r, _) | And_imm (r, _) | Inc r | Dec r | Neg r | Shr_imm (r, _) -> updating r
  | Cmp (x, y) | Test (x, y) | Store_limb (x, y) -> reading [ x; y ]
  | Load_limb (r, i) | Load_byte (r, i, _) -> { (reading [ i ]) with writes = [ r ] }
  | Store_byte (b, _, r) -> reading [ b; r ]
  | Movq_to_xmm (x, r) | Cvtsi2sd (x, r) -> { (reading [ r ]) with float_writes = [ x ] }
  | Movq_from_xmm (r, x) | Cvttsd2si (r, x) -> { (writing [ r ]) with float_reads = [ x ] }
  | Addsd (a, c) | Subsd (a, c) | Mulsd (a, c) | Divsd (a, c) -> { untouched with float_reads = [ a; c ]; float_writes = [ a ] }
  | Ucomisd (a, c) -> { untouched with float_reads = [ a; c ] }
  | Cqo | Jump _ | Jump_equality _ | Trap_if _ | Call _ | Ret | Syscall | Grow_stack _ | Shrink_stack _ | Enter_frame _ | Enter_main_frame _ | Leave_frame -> untouched


let stream_fd = function Stdout -> 1L | Stderr -> 2L
let stream_of = function Out _ -> Stdout | Diagnostic -> Stderr

type branch = On_condition of condition | On_equality of equality
type terminator = Falls_into of label | Jumps_to of label | Branches of branch * label | Returns | Falls_off
type ('r, 'x) block = { name : label; body : ('r, 'x) instr list; ends : terminator }
type selected_block = (virtual_register, float_virtual) block
type program = { blocks : (entry * (reg, xmm) block list) list; globals : int; arrays : (int * room) list }

let transfer = function
  | Jump (Always, l) -> Some (Jumps_to l)
  | Jump ((Overflow | Equal | Not_zero | Not_negative | Greater_or_equal | Greater | Less | Below | Above_or_equal | Less_or_equal | Above | Below_or_equal | Parity) as c, l) ->
      Some (Branches (On_condition c, l))
  | Jump_equality (e, l) -> Some (Branches (On_equality e, l))
  | Mov_imm _ | Mov _ | Load _ | Load_argument _ | Store _ | Load_xmm _ | Store_xmm _ | Movsd _ | Load_global _ | Store_global _ | Lea_array _ | Lea_elements _
  | Load_memory _ | Store_memory _ | Cmp_memory _ | Load_element _ | Store_element _ | Load_f64_element _ | Store_f64_element _ | Add _ | Sub _ | Imul _
  | Imul_imm _ | Cmov _ | Add32 _ | Sub32 _ | Mul32 _ | Add_imm _ | Sub_imm _ | And_imm _ | Cmp _ | Cmp_imm _ | Test _ | Zero _ | Inc _ | Dec _ | Neg _ | Cqo
  | Idiv _ | Mul _ | Div _ | Push _ | Pop _ | Lea_stack _ | Load_stack _ | Lea_message _ | Trap_if _ | Movq_to_xmm _ | Movq_from_xmm _ | Addsd _ | Subsd _
  | Mulsd _ | Divsd _ | Sqrtsd _ | Ucomisd _ | Cvtsi2sd _ | Roundsd _ | Cvttsd2si _ | Shr_imm _ | Or _ | Xor _ | And _ | Store_stack _ | Load_limb _
  | Store_limb _ | Load_byte _ | Store_byte _ | Grow_stack _ | Shrink_stack _ | Enter_frame _ | Enter_main_frame _ | Leave_frame | Call _ | Ret | Syscall ->
      None

type ('r, 'x) builder = { mutable finished : ('r, 'x) block list; mutable open_name : label option; mutable open_body : ('r, 'x) instr list; mutable fallthroughs : int }

let builder () = { finished = []; open_name = None; open_body = []; fallthroughs = 0 }

let closed b ends =
  let name =
    match b.open_name with
    | Some l -> l
    | None ->
        let k = b.fallthroughs in
        b.fallthroughs <- k + 1;
        Fallthrough k
  in
  b.finished <- { name; body = List.rev b.open_body; ends } :: b.finished;
  b.open_name <- None;
  b.open_body <- []

let added b i = match transfer i with Some ends -> closed b ends | None -> b.open_body <- i :: b.open_body

let nothing_open b = match (b.open_name, b.open_body) with None, [] -> true | Some _, _ | None, _ :: _ -> false

let marked b l =
  if not (nothing_open b) then closed b (Falls_into l);
  b.open_name <- Some l

let built b =
  (match b.finished with
  | { name = _; body = _; ends = Branches _ } :: _ -> closed b Falls_off
  | { name = _; body = _; ends = Falls_into _ | Jumps_to _ | Returns | Falls_off } :: _ | [] -> if not (nothing_open b) then closed b Falls_off);
  List.rev b.finished

let blocks_of steps =
  let b = builder () in
  List.iter (function Op i -> added b i | Mark l -> marked b l) steps;
  built b

type selection = {
  mutable next_virtual : int;
  mutable next_label : int;
  integers : (int, virtual_register) Hashtbl.t;
  floats : (int, float_virtual) Hashtbl.t;
  known : (int, known) Hashtbl.t;
  code : (virtual_register, float_virtual) builder;
}

type _ held_in = In_integer : virtual_register -> Vocabulary.integer_valued held_in | In_float : float_virtual -> Vocabulary.f64_valued held_in

let selection () =
  { next_virtual = 0; next_label = 0; integers = Hashtbl.create 64; floats = Hashtbl.create 16; known = Hashtbl.create 16; code = builder () }

let put s i = added s.code i
let puts s instrs = List.iter (put s) instrs
let mark s l = marked s.code l
let steps s list = List.iter (function Op i -> put s i | Mark l -> mark s l) list
let selected s = built s.code

let label s =
  let k = s.next_label in
  s.next_label <- k + 1;
  k

let fresh s =
  let k = s.next_virtual in
  s.next_virtual <- k + 1;
  k

let fresh_integer s = Virtual (Integer_temporary (fresh s))
let fresh_float s = Float_temporary (fresh s)

let temporary s index =
  match Hashtbl.find_opt s.integers index with
  | Some r -> r
  | None ->
      let r = fresh_integer s in
      Hashtbl.replace s.integers index r;
      r

let float_temporary s index =
  match Hashtbl.find_opt s.floats index with
  | Some x -> x
  | None ->
      let x = fresh_float s in
      Hashtbl.replace s.floats index x;
      x

let alias s index r = Hashtbl.replace s.integers index r
let made_into r = function Constant bits -> Mov_imm (r, bits) | Inline_elements k -> Lea_elements (r, k)

let loaded s into index = match Hashtbl.find_opt s.known index with Some made -> put s (made_into into made) | None -> put s (Mov (into, temporary s index))
let same_as s index from =
  alias s index (temporary s from);
  Option.iter (Hashtbl.replace s.known index) (Hashtbl.find_opt s.known from)
let rax = Fixed Fixed_rax
let rcx = Fixed Fixed_rcx
let rdx = Fixed Fixed_rdx
let stack_offset count k = 8 * (count - 1 - k)
let text_written stream text = [ Lea_message (rax, text); Mov_imm (rdx, Int64.of_int (String.length text)); Call (Routine (Write_text stream)) ]
let integer_of : Vocabulary.integer_valued Vocabulary.scalar -> Vocabulary.integer = function Vocabulary.Integer_scalar integer -> integer

let held_in : type k. selection -> k Lower.Value.t -> k held_in =
 fun s v ->
  match Lower.Value.scalar v with
  | Vocabulary.Integer_scalar _ -> In_integer (temporary s (Lower.Value.index v))
  | Vocabulary.F64_scalar -> In_float (float_temporary s (Lower.Value.index v))

let var_in : type k. k Lower.Var.t -> k held_in =
 fun v ->
  match Lower.Var.scalar v with
  | Vocabulary.Integer_scalar _ -> In_integer (Virtual (Integer_variable (Lower.Var.index v)))
  | Vocabulary.F64_scalar -> In_float (Float_variable (Lower.Var.index v))

let integer s (v : Vocabulary.integer_valued Lower.Value.t) = match held_in s v with In_integer r -> r
let float s (v : Vocabulary.f64_valued Lower.Value.t) = match held_in s v with In_float x -> x
let header s h = temporary s (Lower.Header.index h)
let elements s e = temporary s (Lower.Elements.index e)
let bounded s b = temporary s (Lower.Bounded.index b)

let moved_into : type k. selection -> k held_in -> k held_in -> unit =
 fun s into from -> match (into, from) with In_integer d, In_integer f -> put s (Mov (d, f)) | In_float d, In_float f -> put s (Movsd (d, f))

let moved_from : type k. selection -> k held_in -> k Lower.Value.t -> unit =
 fun s into from -> match into with In_integer d -> loaded s d (Lower.Value.index from) | In_float d -> put s (Movsd (d, float s from))

let into_rax : type k. selection -> k Lower.Value.t -> unit =
 fun s v ->
  match Lower.Value.scalar v with
  | Vocabulary.Integer_scalar _ -> loaded s rax (Lower.Value.index v)
  | Vocabulary.F64_scalar -> put s (Movq_from_xmm (rax, float s v))

let from_rax : type k. selection -> k held_in -> unit =
 fun s found -> match found with In_integer r -> put s (Mov (r, rax)) | In_float x -> put s (Movq_to_xmm (x, rax))

let negated = function
  | Vocabulary.Less -> Vocabulary.Greater_equal
  | Vocabulary.Less_equal -> Vocabulary.Greater
  | Vocabulary.Greater -> Vocabulary.Less_equal
  | Vocabulary.Greater_equal -> Vocabulary.Less
  | Vocabulary.Equal -> Vocabulary.Not_equal
  | Vocabulary.Not_equal -> Vocabulary.Equal

let holding integer relation =
  match (Vocabulary.signedness integer, relation) with
  | (Vocabulary.Signed | Vocabulary.Unsigned), Vocabulary.Equal -> Equal
  | (Vocabulary.Signed | Vocabulary.Unsigned), Vocabulary.Not_equal -> Not_zero
  | Vocabulary.Signed, Vocabulary.Less -> Less
  | Vocabulary.Unsigned, Vocabulary.Less -> Below
  | Vocabulary.Signed, Vocabulary.Less_equal -> Less_or_equal
  | Vocabulary.Unsigned, Vocabulary.Less_equal -> Below_or_equal
  | Vocabulary.Signed, Vocabulary.Greater -> Greater
  | Vocabulary.Unsigned, Vocabulary.Greater -> Above
  | Vocabulary.Signed, Vocabulary.Greater_equal -> Greater_or_equal
  | Vocabulary.Unsigned, Vocabulary.Greater_equal -> Above_or_equal

let constant_bits s index = match Hashtbl.find_opt s.known index with Some (Constant bits) -> Some bits | Some (Inline_elements _) | None -> None
let immediate s v = Option.bind (constant_bits s (Lower.Value.index v)) Imm32.of_bits

let element_index s at =
  match Option.bind (constant_bits s (Lower.Bounded.index at)) Element_constant.of_bits with Some k -> By_constant k | None -> By_register (bounded s at)

let element_address s found at =
  let index = element_index s at in
  match (Hashtbl.find_opt s.known (Lower.Elements.index found), index) with
  | Some (Inline_elements array), By_constant at -> Static { array; at }
  | (Some (Inline_elements _ | Constant _) | None), (By_constant _ | By_register _) -> Indexed { elements = elements s found; index }

let compared s left right =
  let l = integer s left in
  match immediate s right with Some n -> put s (Cmp_imm (l, n)) | None -> put s (Cmp (l, integer s right))

let f64_jump s relation l r target =
  match relation with
  | Vocabulary.Greater -> puts s [ Ucomisd (l, r); Jump (Above, target) ]
  | Vocabulary.Greater_equal -> puts s [ Ucomisd (l, r); Jump (Above_or_equal, target) ]
  | Vocabulary.Less -> puts s [ Ucomisd (r, l); Jump (Above, target) ]
  | Vocabulary.Less_equal -> puts s [ Ucomisd (r, l); Jump (Above_or_equal, target) ]
  | Vocabulary.Equal -> puts s [ Ucomisd (l, r); Jump_equality (Ordered_equal, target) ]
  | Vocabulary.Not_equal -> puts s [ Ucomisd (l, r); Jump_equality (Unordered_or_unequal, target) ]

let unless s (Lower.Compare (relation, left, right)) target =
  match Lower.Value.scalar left with
  | Vocabulary.Integer_scalar integer ->
      compared s left right;
      put s (Jump (holding integer (negated relation), target))
  | Vocabulary.F64_scalar ->
      let j = label s in
      f64_jump s relation (float s left) (float s right) (Held_true j);
      put s (Jump (Always, target));
      mark s (Held_true j)

type integer_code = In_place of (virtual_register -> selected list) | Through_rax of selected_step list

let narrowed integer on =
  let overflow = Vocabulary.Overflow integer in
  [ Mov_imm (rdx, Vocabulary.value_bits (Vocabulary.largest integer)); Cmp (on, rdx); Trap_if (Greater, overflow);
    Mov_imm (rdx, Vocabulary.value_bits (Vocabulary.least integer)); Cmp (on, rdx); Trap_if (Less, overflow) ]

let u8_checked t = [ Cmp_imm (t, imm 255); Trap_if (Above, Vocabulary.Overflow Vocabulary.U8) ]

let subtracted integer t r =
  let overflow = Vocabulary.Overflow integer in
  match integer with
  | Vocabulary.I64 -> [ Sub (t, r); Trap_if (Overflow, overflow) ]
  | Vocabulary.I32 -> Sub (t, r) :: narrowed integer t
  | Vocabulary.U8 -> Sub (t, r) :: u8_checked t
  | Vocabulary.U32 -> [ Sub32 (t, r); Trap_if (Below, overflow) ]
  | Vocabulary.U64 -> [ Sub (t, r); Trap_if (Below, overflow) ]

let integer_code k integer operator t =
  let overflow = Vocabulary.Overflow integer in
  let nonzero = [ Test (rcx, rcx); Trap_if (Equal, Vocabulary.Division_by_zero) ] in
  let signed_divide by_minus_one machine =
    ops (nonzero @ [ Cmp_imm (rcx, imm (-1)); Jump (Not_zero, Divides k) ] @ by_minus_one @ [ Jump (Always, Divided k) ])
    @ marking (Divides k) ([ Cqo; Idiv rcx ] @ machine)
    @ [ Mark (Divided k) ]
  in
  match (integer, operator) with
  | Vocabulary.I64, Vocabulary.Add -> In_place (fun r -> [ Add (t, r); Trap_if (Overflow, overflow) ])
  | Vocabulary.I64, Vocabulary.Multiply -> In_place (fun r -> [ Imul (t, r); Trap_if (Overflow, overflow) ])
  | (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.U64 | Vocabulary.I64), Vocabulary.Subtract -> In_place (subtracted integer t)
  | Vocabulary.I32, Vocabulary.Add -> In_place (fun r -> Add (t, r) :: narrowed integer t)
  | Vocabulary.I32, Vocabulary.Multiply -> In_place (fun r -> Imul (t, r) :: narrowed integer t)
  | Vocabulary.U8, Vocabulary.Add -> In_place (fun r -> Add (t, r) :: u8_checked t)
  | Vocabulary.U8, Vocabulary.Multiply -> In_place (fun r -> Imul (t, r) :: u8_checked t)
  | Vocabulary.U32, Vocabulary.Add -> In_place (fun r -> [ Add32 (t, r); Trap_if (Below, overflow) ])
  | Vocabulary.U64, Vocabulary.Add -> In_place (fun r -> [ Add (t, r); Trap_if (Below, overflow) ])
  | Vocabulary.U32, Vocabulary.Multiply -> Through_rax (ops [ Mul32 rcx; Trap_if (Overflow, overflow) ])
  | Vocabulary.U64, Vocabulary.Multiply -> Through_rax (ops [ Mul rcx; Trap_if (Overflow, overflow) ])
  | Vocabulary.I64, Vocabulary.Divide -> Through_rax (signed_divide [ Neg rax; Trap_if (Overflow, overflow) ] [])
  | (Vocabulary.I64 | Vocabulary.I32), Vocabulary.Remainder -> Through_rax (signed_divide [ Zero rax ] [ Mov (rax, rdx) ])
  | Vocabulary.I32, Vocabulary.Divide -> Through_rax (signed_divide [ Neg rax ] [] @ ops (narrowed integer rax))
  | (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.U64), Vocabulary.Divide -> Through_rax (ops (nonzero @ [ Zero rdx; Div rcx ]))
  | (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.U64), Vocabulary.Remainder -> Through_rax (ops (nonzero @ [ Zero rdx; Div rcx; Mov (rax, rdx) ]))

let immediate_in_place integer operator t n =
  let overflow = Vocabulary.Overflow integer in
  match (integer, operator) with
  | Vocabulary.I64, Vocabulary.Add -> Some [ Add_imm (t, n); Trap_if (Overflow, overflow) ]
  | Vocabulary.I64, Vocabulary.Subtract -> Some [ Sub_imm (t, n); Trap_if (Overflow, overflow) ]
  | Vocabulary.I64, Vocabulary.Multiply -> Some [ Imul_imm (t, n); Trap_if (Overflow, overflow) ]
  | Vocabulary.I64, (Vocabulary.Divide | Vocabulary.Remainder)
  | (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.U64), (Vocabulary.Add | Vocabulary.Subtract | Vocabulary.Multiply | Vocabulary.Divide | Vocabulary.Remainder) ->
      None

let integer_arithmetic s kind operator t left right =
  match Option.bind (immediate s right) (fun n -> immediate_in_place kind operator t n) with
  | Some code ->
      loaded s t (Lower.Value.index left);
      puts s code
  | None -> (
      match integer_code (label s) kind operator t with
      | In_place code ->
          let r = integer s right in
          loaded s t (Lower.Value.index left);
          puts s (code r)
      | Through_rax code ->
          loaded s rax (Lower.Value.index left);
          loaded s rcx (Lower.Value.index right);
          steps s code;
          put s (Mov (t, rax)))

let f64_binary (operator : Vocabulary.f64_valued Vocabulary.operator) a b =
  match operator with
  | Vocabulary.Add -> Addsd (a, b)
  | Vocabulary.Subtract -> Subsd (a, b)
  | Vocabulary.Multiply -> Mulsd (a, b)
  | Vocabulary.Divide -> Divsd (a, b)

let printer : type k. k Vocabulary.scalar -> channel -> routine =
 fun scalar channel ->
  match scalar with
  | Vocabulary.Integer_scalar integer -> Digits (Vocabulary.signedness integer, channel)
  | Vocabulary.F64_scalar -> Print_f64 channel

let define_known s index made =
  Hashtbl.replace s.known index made;
  put s (made_into (temporary s index) made)

let rec definition s (Lower.Define (defined, operation)) = define s defined operation

and define : type t. selection -> t -> t Lower.operation -> unit =
 fun s defined operation ->
  match operation with
  | Lower.Constant value -> define_known s (Lower.Value.index defined) (Constant (Vocabulary.value_bits value))
  | Lower.F64_constant f -> puts s [ Mov_imm (rax, Vocabulary.F64.bits f); Movq_to_xmm (float s defined, rax) ]
  | Lower.Get var -> moved_into s (held_in s defined) (var_in var)
  | Lower.Read_global global -> (
      let slot = Global (Lower.Global.index global) in
      match held_in s defined with
      | In_integer r -> put s (Load_global (r, slot))
      | In_float x -> puts s [ Load_global (rax, slot); Movq_to_xmm (x, rax) ])
  | Lower.Arithmetic { operator; left; right } -> (
      match held_in s defined with
      | In_integer t -> integer_arithmetic s (integer_of (Lower.Value.scalar left)) operator t left right
      | In_float t -> puts s [ Movsd (t, float s left); f64_binary operator t (float s right) ])
  | Lower.Negate negated -> (
      match held_in s defined with
      | In_integer t ->
          let x = integer s negated in
          puts s (Zero t :: subtracted (integer_of (Lower.Value.scalar negated)) t x)
      | In_float t -> puts s [ Movq_from_xmm (rax, float s negated); Mov_imm (rcx, Int64.min_int); Xor (rax, rcx); Movq_to_xmm (t, rax) ])
  | Lower.Call { func; arguments } ->
      invoke s (Lower.Func.index func) arguments;
      from_rax s (held_in s defined)
  | Lower.Sqrt argument -> put s (Sqrtsd (float s defined, float s argument))
  | Lower.To_f64 argument -> (
      let t = float s defined in
      let a = integer s argument in
      match Lower.Value.scalar argument with
      | Vocabulary.Integer_scalar Vocabulary.U64 ->
          let k = label s in
          puts s
            [ Mov (rax, a); Test (rax, rax); Jump (Not_negative, Unhalved k); Mov (rcx, rax); Shr_imm (rax, 1); And_imm (rcx, imm 1); Or (rax, rcx);
              Cvtsi2sd (t, rax); Addsd (t, t); Jump (Always, Converted k) ];
          mark s (Unhalved k);
          put s (Cvtsi2sd (t, rax));
          mark s (Converted k)
      | Vocabulary.Integer_scalar (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.I64) -> put s (Cvtsi2sd (t, a)))
  | Lower.Widened { argument; wider = _ } -> same_as s (Lower.Value.index defined) (Lower.Value.index argument)
  | Lower.Rounded_to_i64 { argument; rounding } ->
      let a = float s argument in
      let r =
        match rounding with
        | Vocabulary.Ties_to_even ->
            let r = fresh_float s in
            put s (Roundsd (r, a));
            r
        | Vocabulary.Toward_zero -> a
      in
      let c = fresh_float s in
      puts s
        [ Mov_imm (rcx, 0x43E0000000000000L); Movq_to_xmm (c, rcx); Ucomisd (c, r); Trap_if (Below_or_equal, Vocabulary.No_i64);
          Mov_imm (rcx, 0xC3E0000000000000L); Movq_to_xmm (c, rcx); Ucomisd (r, c); Trap_if (Below, Vocabulary.No_i64); Cvttsd2si (integer s defined, r) ]
  | Lower.Choose { condition; chosen; otherwise } -> (
      let into = held_in s defined in
      match (into, condition, Lower.constant_given chosen, Lower.constant_given otherwise) with
      | In_integer t, Lower.Compare (relation, left, right), Some chosen_bits, Some otherwise_bits -> (
          match Lower.Value.scalar left with
          | Vocabulary.Integer_scalar integer ->
              compared s left right;
              puts s [ Mov_imm (t, otherwise_bits); Mov_imm (rdx, chosen_bits); Cmov (holding integer relation, t, rdx) ]
          | Vocabulary.F64_scalar -> branches s into condition chosen otherwise)
      | (In_integer _ | In_float _), Lower.Compare _, (Some _ | None), (Some _ | None) -> branches s into condition chosen otherwise)
  | Lower.Global_header global -> put s (Lea_array (header s defined, Lower.Array_global.index global))
  | Lower.Choose_header { condition; chosen; otherwise } ->
      let t = header s defined in
      let k = label s in
      unless s condition (Otherwise k);
      List.iter (definition s) chosen.computed;
      puts s [ Mov (t, header s chosen.gives); Jump (Always, Joined k) ];
      mark s (Otherwise k);
      List.iter (definition s) otherwise.computed;
      put s (Mov (t, header s otherwise.gives));
      mark s (Joined k)
  | Lower.Length found -> put s (Load_memory (integer s defined, Length_at (header s found)))
  | Lower.Elements_pointer found -> put s (Load_memory (elements s defined, Elements_at (header s found)))
  | Lower.Fixed_elements global -> define_known s (Lower.Elements.index defined) (Inline_elements (Lower.Array_global.index global))
  | Lower.Bounds_checked { index; header = found } ->
      let i = integer s index in
      puts s [ Cmp_memory (i, Length_at (header s found)); Trap_if (Above_or_equal, Vocabulary.Index_out_of_bounds) ];
      same_as s (Lower.Bounded.index defined) (Lower.Value.index index)
  | Lower.Known_in_bounds index -> same_as s (Lower.Bounded.index defined) (Lower.Value.index index)
  | Lower.Element_at { elements = found; at } -> (
      let address = element_address s found at in
      match held_in s defined with
      | In_integer into -> put s (Load_element { into; address; load = scalar_load (Lower.Elements.scalar found) })
      | In_float into -> put s (Load_f64_element { into; address }))
  | Lower.Offset { index; by } ->
      let t = integer s defined in
      loaded s t (Lower.Bounded.index index);
      put s (Add_imm (t, imm (Lower.Small.int by)))

and branches : type k. selection -> k held_in -> Lower.comparison -> k Lower.Value.t Lower.giving -> k Lower.Value.t Lower.giving -> unit =
 fun s into condition chosen otherwise ->
  let k = label s in
  unless s condition (Otherwise k);
  List.iter (definition s) chosen.computed;
  moved_from s into chosen.gives;
  put s (Jump (Always, Joined k));
  mark s (Otherwise k);
  List.iter (definition s) otherwise.computed;
  moved_from s into otherwise.gives;
  mark s (Joined k)

and invoke s index arguments =
  List.iter
    (function
      | Lower.Scalar_argument v -> (
          match held_in s v with In_integer r -> put s (Push r) | In_float x -> puts s [ Movq_from_xmm (rax, x); Push rax ])
      | Lower.Array_argument h -> put s (Push (header s h)))
    arguments;
  put s (Call (Defined index));
  match arguments with [] -> () | _ :: _ -> put s (Shrink_stack (Stack_bytes.of_int (8 * List.length arguments)))

let rec statement : type r. selection -> (selection -> r -> unit) -> r Lower.statement -> unit =
 fun s returned found ->
  match found with
  | Lower.Compute d -> definition s d
  | Lower.Set (var, value) -> moved_from s (var_in var) value
  | Lower.Set_element { elements = found; at; value } -> (
      let address = element_address s found at in
      match held_in s value with
      | In_integer from -> put s (Store_element { address; from; width = scalar_width (Lower.Elements.scalar found) })
      | In_float from -> put s (Store_f64_element { address; from }))
  | Lower.Push { header = found; value } ->
      into_rax s value;
      puts s [ Mov (rdx, header s found); Call (Routine (Array_push (scalar_width (Lower.Header.scalar found)))) ]
  | Lower.Print { ending; value } ->
      into_rax s value;
      put s (Call (Routine (printer (Lower.Value.scalar value) (Out ending))))
  | Lower.Draw_line { x1; y1; x2; y2 } ->
      let pushed = [ x1; y1; x2; y2 ] in
      List.iter (fun v -> puts s [ Movq_from_xmm (rax, float s v); Push rax ]) pushed;
      let shown k ending = [ Load_stack (rax, stack_offset (List.length pushed) k); Call (Routine (Print_f64 (Out ending))) ] in
      let between = text_written Stdout Vocabulary.line_between in
      puts s
        (text_written Stdout Vocabulary.line_start
        @ shown 0 Vocabulary.Same_line
        @ between @ shown 1 Vocabulary.Same_line
        @ between @ shown 2 Vocabulary.Same_line
        @ between @ shown 3 Vocabulary.Newline
        @ [ Shrink_stack (Stack_bytes.of_int (8 * List.length pushed)) ])
  | Lower.Expect { at; relation; actual; expected } ->
      let k = label s in
      let scalar = Lower.Value.scalar actual in
      (match (held_in s actual, held_in s expected) with
      | In_integer a, In_integer e -> puts s [ Cmp (a, e); Jump (holding (integer_of scalar) relation, Passed k); Push e; Push a ]
      | In_float a, In_float e ->
          f64_jump s relation a e (Passed k);
          puts s [ Movq_from_xmm (rax, e); Push rax; Movq_from_xmm (rax, a); Push rax ]);
      let shown k = [ Load_stack (rax, stack_offset 2 k); Call (Routine (printer scalar Diagnostic)) ] in
      let piece = function
        | Vocabulary.Text text -> text_written Stderr text
        | Vocabulary.Expected -> shown 0
        | Vocabulary.Got -> shown 1
      in
      puts s (List.concat_map piece (Vocabulary.expect_message at relation));
      put s (Call (Routine Expect_failed));
      mark s (Passed k)
  | Lower.Run { func; arguments } -> invoke s (Lower.Func.index func) arguments
  | Lower.If { condition; chosen; otherwise } ->
      let k = label s in
      unless s condition (Otherwise k);
      List.iter (statement s returned) chosen;
      put s (Jump (Always, Joined k));
      mark s (Otherwise k);
      List.iter (statement s returned) otherwise;
      mark s (Joined k)
  | Lower.While { computed; condition; body } ->
      let k = label s in
      mark s (Loop_top k);
      List.iter (definition s) computed;
      unless s condition (Loop_exit k);
      List.iter (statement s returned) body;
      put s (Jump (Always, Loop_top k));
      mark s (Loop_exit k)
  | Lower.Range { counter; lo; hi; proved; body } ->
      let k = label s in
      let c = integer s counter in
      loaded s c (Lower.Value.index lo);
      List.iter (fun at -> alias s (Lower.Bounded.index at) c) proved;
      mark s (Loop_top k);
      compared s counter hi;
      put s (Jump (holding (integer_of (Lower.Value.scalar counter)) Vocabulary.Greater_equal, Loop_exit k));
      List.iter (statement s returned) body;
      puts s [ Inc c; Jump (Always, Loop_top k) ];
      mark s (Loop_exit k)
  | Lower.Return r -> returned s r

let never_returned _ n = Vocabulary.never n

let stored_item : type k. selection -> width -> int -> virtual_register -> int -> k Lower.Value.t -> unit =
 fun s w array e j item ->
  let address =
    match Element_constant.of_bits (Int64.of_int j) with
    | Some at -> Static { array; at }
    | None ->
        let r = fresh_integer s in
        put s (Mov_imm (r, Int64.of_int j));
        Indexed { elements = e; index = By_register r }
  in
  match held_in s item with
  | In_integer from -> put s (Store_element { address; from; width = w })
  | In_float from -> put s (Store_f64_element { address; from })

let top s = function
  | Lower.Set_global { global; value } -> (
      let slot = Global (Lower.Global.index global) in
      match held_in s value with
      | In_integer r -> put s (Store_global (slot, r))
      | In_float x -> puts s [ Movq_from_xmm (rax, x); Store_global (slot, rax) ])
  | Lower.Set_array_global { global; elements = items } ->
      let k = Lower.Array_global.index global in
      let { width = w; slots } = room_of global items in
      let length = List.length items in
      let h = fresh_integer s in
      let e = fresh_integer s in
      let bytes = Vocabulary.element_bytes (Vocabulary.Some_scalar (Lower.Array_global.scalar global)) * length in
      puts s
        [ Load_global (rax, Heap_used); Add_imm (rax, imm bytes); Store_global (Heap_used, rax);
          Cmp_imm (rax, imm Vocabulary.heap_budget_bytes); Trap_if (Above, Vocabulary.Out_of_memory) ];
      puts s
        [ Lea_array (h, k); Mov_imm (rax, Int64.of_int length); Store_memory (Length_at h, rax); Mov_imm (rax, Int64.of_int slots);
          Store_memory (Capacity_at h, rax); Lea_elements (e, k); Store_memory (Elements_at h, e) ];
      List.iteri (stored_item s w k e) items
  | Lower.Main_statement found -> statement s never_returned found

let returned_value : type k. selection -> k Lower.Value.t -> unit =
 fun s value ->
  into_rax s value;
  closed s.code Returns

let returned_nothing s () = closed s.code Returns

let rec valued : type k. selection -> k Lower.valued_body -> unit =
 fun s { Lower.earlier; last } ->
  List.iter (statement s returned_value) earlier;
  match last with
  | Lower.Ends_with_return v -> returned_value s v
  | Lower.Ends_with_if { condition; chosen; otherwise } ->
      let k = label s in
      unless s condition (Otherwise k);
      valued s chosen;
      mark s (Otherwise k);
      valued s otherwise

let select f =
  let s = selection () in
  let parameters = match f with Lower.Valued { id = _; parameters; body = _ } | Lower.Void { id = _; parameters; body = _ } -> parameters in
  let count = List.length parameters in
  List.iteri
    (fun k parameter ->
      let at = count - 1 - k in
      match parameter with
      | Lower.Scalar_parameter v -> (
          match held_in s v with In_integer r -> put s (Load_argument (r, at)) | In_float x -> puts s [ Load_argument (rax, at); Movq_to_xmm (x, rax) ])
      | Lower.Array_parameter h -> put s (Load_argument (header s h, at)))
    parameters;
  (match f with
  | Lower.Valued { id = _; parameters = _; body } -> valued s body
  | Lower.Void { id = _; parameters = _; body } -> List.iter (statement s returned_nothing) body);
  selected s

let select_main main =
  let s = selection () in
  List.iter (top s) main;
  selected s

type ('r, 'x) shape =
  | Integer_move of 'r * 'r
  | Float_move of 'x * 'x
  | Makes of 'r * known
  | Defines_only of 'r
  | Argument_loaded of 'r * int
  | Calls_defined
  | Other

let shape = function
  | Mov (d, s) -> Integer_move (d, s)
  | Movsd (d, s) -> Float_move (d, s)
  | Mov_imm (r, bits) -> Makes (r, Constant bits)
  | Lea_elements (r, k) -> Makes (r, Inline_elements k)
  | Lea_array (r, _) | Load_global (r, _) | Load_memory (r, _) -> Defines_only r
  | Load_argument (r, k) -> Argument_loaded (r, k)
  | Call (Defined _) -> Calls_defined
  | Call (Routine _)
  | Load _ | Store _ | Load_xmm _ | Store_xmm _ | Store_global _ | Store_memory _ | Cmp_memory _ | Load_element _ | Store_element _ | Load_f64_element _
  | Store_f64_element _ | Add _ | Sub _ | Imul _ | Imul_imm _ | Cmov _ | Add32 _ | Sub32 _ | Mul32 _ | Add_imm _ | Sub_imm _ | And_imm _ | Cmp _
  | Cmp_imm _ | Test _ | Zero _ | Inc _ | Dec _ | Neg _ | Cqo | Idiv _ | Mul _ | Div _ | Push _ | Pop _ | Lea_stack _ | Load_stack _ | Lea_message _
  | Jump _ | Jump_equality _ | Trap_if _ | Movq_to_xmm _ | Movq_from_xmm _ | Addsd _ | Subsd _ | Mulsd _ | Divsd _ | Sqrtsd _ | Ucomisd _ | Cvtsi2sd _ | Roundsd _
  | Cvttsd2si _ | Shr_imm _ | Or _ | Xor _ | And _ | Store_stack _ | Load_limb _ | Store_limb _ | Load_byte _ | Store_byte _ | Ret | Syscall | Grow_stack _
  | Shrink_stack _ | Enter_frame _ | Enter_main_frame _ | Leave_frame ->
      Other

type home = Home_r8 | Home_r9 | Home_r10 | Home_r12 | Home_r13 | Home_r14 | Home_r15
type float_home = Home_xmm2 | Home_xmm3 | Home_xmm4 | Home_xmm5 | Home_xmm6 | Home_xmm7

let home_reg = function Home_r8 -> R8 | Home_r9 -> R9 | Home_r10 -> R10 | Home_r12 -> R12 | Home_r13 -> R13 | Home_r14 -> R14 | Home_r15 -> R15
let home_xmm = function Home_xmm2 -> Xmm2 | Home_xmm3 -> Xmm3 | Home_xmm4 -> Xmm4 | Home_xmm5 -> Xmm5 | Home_xmm6 -> Xmm6 | Home_xmm7 -> Xmm7

type integer_location = In_register of home | Integer_spilled of integer_slot | Remade of known
type float_location = In_xmm of float_home | Float_spilled of int
type operand_place = In of reg | At of slot | Again of known
type spill_home = Slot_home of slot | Remake of known

module Allocation : sig
  type t

  val make : (integer_virtual * integer_location) list -> (float_virtual * float_location) list -> frame -> t
  val integer : t -> integer_virtual -> integer_location
  val float : t -> float_virtual -> float_location
  val frame : t -> frame
end = struct
  type t = { integers : (integer_virtual, integer_location) Hashtbl.t; floats : (float_virtual, float_location) Hashtbl.t; frame : frame }

  let make integers floats frame =
    let table pairs =
      let t = Hashtbl.create 64 in
      List.iter (fun (v, location) -> Hashtbl.replace t v location) pairs;
      t
    in
    { integers = table integers; floats = table floats; frame }

  let integer { integers; floats = _; frame = _ } v =
    match Hashtbl.find_opt integers v with Some location -> location | None -> invalid_arg "Allocation.integer: a virtual the allocation was not made from"

  let float { integers = _; floats; frame = _ } v =
    match Hashtbl.find_opt floats v with Some location -> location | None -> invalid_arg "Allocation.float: a virtual the allocation was not made from"

  let frame { integers = _; floats = _; frame } = frame
end

let virtuals_of registers = List.filter_map (function Virtual v -> Some v | Fixed _ -> None) registers

let read_anywhere blocks =
  let integers = Hashtbl.create 64 and floats = Hashtbl.create 16 in
  List.iter
    (fun { name = _; body; ends = _ } ->
      List.iter
        (fun i ->
          let { reads; writes = _; float_reads; float_writes = _ } = uses i in
          List.iter (fun v -> Hashtbl.replace integers v ()) (virtuals_of reads);
          List.iter (fun x -> Hashtbl.replace floats x ()) float_reads)
        body)
    blocks;
  (integers, floats)

let unread_dropped blocks =
  let integers, floats = read_anywhere blocks in
  let unread = function Virtual v -> not (Hashtbl.mem integers v) | Fixed _ -> false in
  let kept i =
    match shape i with
    | Defines_only r | Makes (r, _) | Integer_move (r, _) -> not (unread r)
    | Float_move (x, _) -> Hashtbl.mem floats x
    | Argument_loaded _ | Calls_defined | Other -> true
  in
  List.map (fun { name; body; ends } -> { name; body = List.filter kept body; ends }) blocks

let pool = [ Home_r8; Home_r9; Home_r10; Home_r12; Home_r13; Home_r14; Home_r15 ]
let float_pool = [ Home_xmm2; Home_xmm3; Home_xmm4; Home_xmm5; Home_xmm6; Home_xmm7 ]

type any_virtual = Integer_virtual of integer_virtual | Float_virtual of float_virtual
type forward = Integer_forward of int * integer_virtual | Float_forward of int * float_virtual

let forwardable = function
  | Integer_move (Virtual (Integer_temporary t), Virtual (Integer_variable v)) -> Some (Integer_forward (t, Integer_variable v))
  | Float_move (Float_temporary t, Float_variable v) -> Some (Float_forward (t, Float_variable v))
  | Integer_move ((Virtual (Integer_temporary _ | Integer_variable _) | Fixed _), (Virtual (Integer_temporary _) | Fixed _))
  | Integer_move ((Virtual (Integer_variable _) | Fixed _), Virtual (Integer_variable _))
  | Float_move (Float_temporary _, Float_temporary _)
  | Float_move (Float_variable _, (Float_temporary _ | Float_variable _))
  | Makes _ | Defines_only _ | Argument_loaded _ | Calls_defined | Other ->
      None

let label_index blocks =
  let index = Hashtbl.create 64 in
  Array.iteri (fun k { name; body = _; ends = _ } -> Hashtbl.replace index name k) blocks;
  index

let successors index k ends =
  let at l = match Hashtbl.find_opt index l with Some j -> j | None -> invalid_arg "successors: a jump to a label no block has" in
  match ends with Falls_into l | Jumps_to l -> [ at l ] | Branches (_, l) -> [ at l; k + 1 ] | Falls_off | Returns -> []

let back_edges blocks =
  let index = label_index blocks in
  List.concat
    (List.mapi (fun k { name = _; body = _; ends } -> List.filter_map (fun j -> if j <= k then Some (j, k) else None) (successors index k ends)) (Array.to_list blocks))

let reads_forwarded blocks =
  let blocks = Array.of_list blocks in
  let crossing = Array.make (Array.length blocks + 1) false in
  List.iter
    (fun (top, latch) ->
      crossing.(top) <- true;
      crossing.(latch + 1) <- true)
    (back_edges blocks);
  let code = Array.of_list (List.concat (List.mapi (fun b { name = _; body; ends = _ } -> List.map (fun i -> (b, i)) body) (Array.to_list blocks))) in
  let n = Array.length code in
  let last = Hashtbl.create 64 and written = Hashtbl.create 64 in
  Array.iteri
    (fun p (_, i) ->
      let { reads; writes; float_reads; float_writes } = uses i in
      List.iter (fun v -> Hashtbl.replace last (Integer_virtual v) p) (virtuals_of (reads @ writes));
      List.iter (fun x -> Hashtbl.replace last (Float_virtual x) p) (float_reads @ float_writes);
      List.iter (fun v -> Hashtbl.replace written (Integer_virtual v) ((match Hashtbl.find_opt written (Integer_virtual v) with Some k -> k | None -> 0) + 1)) (virtuals_of writes);
      List.iter (fun x -> Hashtbl.replace written (Float_virtual x) ((match Hashtbl.find_opt written (Float_virtual x) with Some k -> k | None -> 0) + 1)) float_writes)
    code;
  let dropped = Array.make n false in
  let clear p q key =
    let ok = ref true in
    for k = p + 1 to q do
      let before, _ = code.(k - 1) and here, i = code.(k) in
      for b = before + 1 to here do
        if crossing.(b) then ok := false
      done;
      let { reads = _; writes; float_reads = _; float_writes } = uses i in
      match key with
      | Integer_virtual v -> if List.mem (Virtual v) writes then ok := false
      | Float_virtual x -> if List.mem x float_writes then ok := false
    done;
    !ok
  in
  for p = 0 to n - 1 do
    match forwardable (shape (snd code.(p))) with
    | Some (Integer_forward (t, variable)) ->
        let temporary = Integer_temporary t in
        let q = Hashtbl.find last (Integer_virtual temporary) in
        if Hashtbl.find_opt written (Integer_virtual temporary) = Some 1 && clear p q (Integer_virtual variable) then (
          dropped.(p) <- true;
          let renamed = function
            | Virtual (Integer_temporary u) -> if u = t then Virtual variable else Virtual (Integer_temporary u)
            | (Virtual (Integer_variable _) | Fixed _) as r -> r
          in
          for k = p + 1 to q do
            let b, i = code.(k) in
            code.(k) <- (b, mapped renamed Fun.id i)
          done)
    | Some (Float_forward (t, variable)) ->
        let temporary = Float_temporary t in
        let q = Hashtbl.find last (Float_virtual temporary) in
        if Hashtbl.find_opt written (Float_virtual temporary) = Some 1 && clear p q (Float_virtual variable) then (
          dropped.(p) <- true;
          let renamed = function Float_temporary u -> if u = t then variable else Float_temporary u | Float_variable u -> Float_variable u in
          for k = p + 1 to q do
            let b, i = code.(k) in
            code.(k) <- (b, mapped Fun.id renamed i)
          done)
    | None -> ()
  done;
  let kept = List.filteri (fun p _ -> not dropped.(p)) (Array.to_list code) in
  Array.to_list (Array.mapi (fun b { name; body = _; ends } -> { name; body = List.filter_map (fun (c, i) -> if c = b then Some i else None) kept; ends }) blocks)

module Live = Set.Make (struct
  type t = any_virtual

  let compare = compare
end)

let live_before i live =
  let { reads; writes; float_reads; float_writes } = uses i in
  let live = List.fold_left (fun s v -> Live.remove (Integer_virtual v) s) live (virtuals_of writes) in
  let live = List.fold_left (fun s x -> Live.remove (Float_virtual x) s) live float_writes in
  let live = List.fold_left (fun s v -> Live.add (Integer_virtual v) s) live (virtuals_of reads) in
  List.fold_left (fun s x -> Live.add (Float_virtual x) s) live float_reads

let liveness blocks =
  let n = Array.length blocks in
  let index = label_index blocks in
  let live_in = Array.make n Live.empty and live_out = Array.make n Live.empty in
  let changed = ref true in
  while !changed do
    changed := false;
    for k = n - 1 downto 0 do
      let { name = _; body; ends } = blocks.(k) in
      let out = List.fold_left (fun s j -> Live.union s live_in.(j)) Live.empty (successors index k ends) in
      let entering = List.fold_right live_before body out in
      if not (Live.equal out live_out.(k) && Live.equal entering live_in.(k)) then (
        changed := true;
        live_out.(k) <- out;
        live_in.(k) <- entering)
    done
  done;
  (live_in, live_out)


type interval = { start : int; finish : int }

let touched table v p =
  match Hashtbl.find_opt table v with
  | Some { start; finish } -> Hashtbl.replace table v { start = min start p; finish = max finish p }
  | None -> Hashtbl.replace table v { start = p; finish = p }

let by_start table = List.sort (fun (a, i) (b, j) -> if i.start <> j.start then compare i.start j.start else compare a b) (Hashtbl.fold (fun v i all -> (v, i) :: all) table [])

let scanned pool spilled_anyway weight hint intervals =
  let homes = Hashtbl.create 64 in
  let spilled = ref [] in
  let active = ref [] in
  let finishes = Hashtbl.create 64 in
  List.iter (fun (v, { start = _; finish }) -> Hashtbl.replace finishes v finish) intervals;
  let now = ref 0 in
  let weight v = weight v * 1024 / (Hashtbl.find finishes v - !now + 1) in
  List.iter
    (fun (v, it) ->
      now := it.start;
      active := List.filter (fun (_, a, _) -> a.finish >= it.start) !active;
      let dying = match hint v with Some u -> List.find_opt (fun (w, a, _) -> w = u && a.finish = it.start) !active | None -> None in
      if spilled_anyway it then spilled := v :: !spilled
      else
        match dying with
        | Some (u, _, r) ->
            Hashtbl.replace homes v r;
            active := (v, it, r) :: List.filter (fun (w, _, _) -> w <> u) !active
        | None -> (
        let taken = List.map (fun (_, _, r) -> r) !active in
        match List.find_opt (fun r -> not (List.mem r taken)) pool with
        | Some r ->
            Hashtbl.replace homes v r;
            active := (v, it, r) :: !active
        | None -> (
            let lighter (w, a, r) best =
              match best with
              | Some (u, b, _) when weight u < weight w || (weight u = weight w && b.finish >= a.finish) -> best
              | Some _ | None -> Some (w, a, r)
            in
            let lightest = List.fold_left (fun best found -> lighter found best) None !active in
            match lightest with
            | Some (w, a, r) when weight w < weight v || (weight w = weight v && a.finish > it.finish) ->
                Hashtbl.remove homes w;
                spilled := w :: !spilled;
                Hashtbl.replace homes v r;
                active := (v, it, r) :: List.filter (fun (u, _, _) -> u <> w) !active
            | Some _ | None -> spilled := v :: !spilled)))
    intervals;
  (homes, List.rev !spilled)

let allocate blocks =
  let blocks = Array.of_list blocks in
  let n = Array.length blocks in
  let live_in, live_out = liveness blocks in
  let starts = Array.make n 0 and finishes_at = Array.make n 0 in
  let positioned = ref [] and next = ref 0 in
  Array.iteri
    (fun k { name = _; body; ends = _ } ->
      starts.(k) <- !next;
      incr next;
      List.iter
        (fun i ->
          positioned := (!next, i) :: !positioned;
          incr next)
        body;
      finishes_at.(k) <- !next;
      incr next)
    blocks;
  let code = List.rev !positioned in
  let loops = List.map (fun (top, latch) -> (starts.(top), finishes_at.(latch))) (back_edges blocks) in
  let integers = Hashtbl.create 64 and floats = Hashtbl.create 16 in
  let calls = ref [] in
  let integer_hints = Hashtbl.create 64 and float_hints = Hashtbl.create 16 in
  let written = Hashtbl.create 64 and arguments = Hashtbl.create 8 and makes = Hashtbl.create 16 in
  List.iter
    (fun (p, i) ->
      (match shape i with
      | Calls_defined -> calls := p :: !calls
      | Makes (Virtual v, made) -> Hashtbl.replace makes v made
      | Integer_move (Virtual d, Virtual s) -> if not (Hashtbl.mem integer_hints d) then Hashtbl.replace integer_hints d s
      | Float_move (d, s) -> if not (Hashtbl.mem float_hints d) then Hashtbl.replace float_hints d s
      | Argument_loaded (Virtual v, k) -> Hashtbl.replace arguments v k
      | Integer_move ((Virtual _ | Fixed _), _) | Argument_loaded (Fixed _, _) | Makes (Fixed _, _) | Defines_only _ | Other -> ());
      let { reads; writes; float_reads; float_writes } = uses i in
      List.iter (fun v -> touched integers v p) (virtuals_of (reads @ writes));
      List.iter (fun x -> touched floats x p) (float_reads @ float_writes);
      List.iter (fun v -> Hashtbl.replace written v ((match Hashtbl.find_opt written v with Some k -> k | None -> 0) + 1)) (virtuals_of writes))
    code;
  let live_at positions sets =
    Array.iteri (fun k live -> Live.iter (function Integer_virtual v -> touched integers v positions.(k) | Float_virtual x -> touched floats x positions.(k)) live) sets
  in
  live_at starts live_in;
  live_at finishes_at live_out;
  let depth p = List.length (List.filter (fun (top, exit) -> top <= p && p <= exit) loops) in
  let weights = Hashtbl.create 64 in
  let weighed key p = Hashtbl.replace weights key ((match Hashtbl.find_opt weights key with Some w -> w | None -> 0) + (1 lsl (3 * min 6 (depth p)))) in
  List.iter
    (fun (p, i) ->
      let { reads; writes; float_reads; float_writes } = uses i in
      List.iter (fun v -> weighed (Integer_virtual v) p) (virtuals_of (reads @ writes));
      List.iter (fun x -> weighed (Float_virtual x) p) (float_reads @ float_writes))
    code;
  let weight key = match Hashtbl.find_opt weights key with Some w -> w | None -> 0 in
  let crosses_call { start; finish } = List.exists (fun p -> start < p && p < finish) !calls in
  let remade v = if Hashtbl.find_opt written v = Some 1 then Hashtbl.find_opt makes v else None in
  let integer_weight v = match remade v with Some _ -> 0 | None -> weight (Integer_virtual v) in
  let integer_homes, integer_spilled = scanned pool (fun _ -> false) integer_weight (Hashtbl.find_opt integer_hints) (by_start integers) in
  let float_homes, float_spilled = scanned float_pool crosses_call (fun x -> weight (Float_virtual x)) (Hashtbl.find_opt float_hints) (by_start floats) in
  let slotless v =
    match remade v with
    | Some made -> Some (Remade made)
    | None -> if Hashtbl.find_opt written v = Some 1 then Option.map (fun k -> Integer_spilled (Argument k)) (Hashtbl.find_opt arguments v) else None
  in
  let own = List.filter (fun v -> Option.is_none (slotless v)) integer_spilled in
  let slots = List.length own in
  Allocation.make
    (List.mapi (fun k v -> (v, Integer_spilled (Spill k))) own
    @ List.filter_map (fun v -> Option.map (fun home -> (v, home)) (slotless v)) integer_spilled
    @ Hashtbl.fold (fun v r all -> (v, In_register r) :: all) integer_homes [])
    (List.mapi (fun k x -> (x, Float_spilled k)) float_spilled @ Hashtbl.fold (fun x r all -> (x, In_xmm r) :: all) float_homes [])
    { spills = slots; float_spills = List.length float_spilled; saved = 0 }

let integer_scratch = [ R11; Rsi; Rdi ]
let float_scratch = [ Xmm0; Xmm1 ]

let placed allocation i =
  let place = function
    | Fixed r -> In (fixed_reg r)
    | Virtual v -> ( match Allocation.integer allocation v with In_register h -> In (home_reg h) | Integer_spilled slot -> At (integer_at slot) | Remade made -> Again made)
  in
  let frame = Allocation.frame allocation in
  let float_location = Allocation.float allocation in
  let general () =
    let { reads; writes; float_reads; float_writes } = uses i in
    let in_scratch spills free v home =
      match List.find_opt (fun (u, _, _) -> u = v) !spills with
      | Some (_, _, r) -> r
      | None -> (
          match !free with
          | r :: rest ->
              free := rest;
              spills := (v, home, r) :: !spills;
              r
          | [] -> invalid_arg "placed: more spilled operands than scratch")
    in
    let spills = ref [] and free = ref integer_scratch in
    let float_spills = ref [] and float_free = ref float_scratch in
    let register = function
      | Fixed r -> fixed_reg r
      | Virtual v -> (
          match Allocation.integer allocation v with
          | In_register h -> home_reg h
          | Integer_spilled slot -> in_scratch spills free v (Slot_home (integer_at slot))
          | Remade made -> in_scratch spills free v (Remake made))
    in
    let xmm_of x = match float_location x with In_xmm h -> home_xmm h | Float_spilled k -> in_scratch float_spills float_free x (float_at frame k) in
    let machine = mapped register xmm_of i in
    let spills = List.rev !spills and float_spills = List.rev !float_spills in
    let read_virtuals = virtuals_of reads and written_virtuals = virtuals_of writes in
    let reloaded r = function Slot_home slot -> Load (r, slot) | Remake made -> made_into r made in
    let stored r = function Slot_home slot -> Store (slot, r) | Remake _ -> invalid_arg "placed: a write to a remade value" in
    List.filter_map (fun (v, home, r) -> if List.mem v read_virtuals then Some (reloaded r home) else None) spills
    @ List.filter_map (fun (x, slot, r) -> if List.mem x float_reads then Some (Load_xmm (r, slot)) else None) float_spills
    @ [ machine ]
    @ List.filter_map (fun (v, home, r) -> if List.mem v written_virtuals then Some (stored r home) else None) spills
    @ List.filter_map (fun (x, slot, r) -> if List.mem x float_writes then Some (Store_xmm (slot, r)) else None) float_spills
  in
  match shape i with
  | Argument_loaded (r, k) when place r = At (argument_at k) -> []
  | Makes (r, _) -> ( match place r with Again _ -> [] | In _ | At _ -> general ())
  | Integer_move (d, s) -> (
      match (place d, place s) with
      | In d, In s -> if d = s then [] else [ Mov (d, s) ]
      | At slot, In s -> [ Store (slot, s) ]
      | In d, At slot -> [ Load (d, slot) ]
      | At d, At s -> [ Load (R11, s); Store (d, R11) ]
      | In d, Again made -> [ made_into d made ]
      | At d, Again made -> [ made_into R11 made; Store (d, R11) ]
      | Again _, (In _ | At _ | Again _) -> invalid_arg "placed: a move into a remade value")
  | Float_move (d, s) -> (
      match (float_location d, float_location s) with
      | In_xmm d, In_xmm s -> if d = s then [] else [ Movsd (home_xmm d, home_xmm s) ]
      | Float_spilled k, In_xmm s -> [ Store_xmm (float_at frame k, home_xmm s) ]
      | In_xmm d, Float_spilled k -> [ Load_xmm (home_xmm d, float_at frame k) ]
      | Float_spilled d, Float_spilled s -> [ Load_xmm (Xmm0, float_at frame s); Store_xmm (float_at frame d, Xmm0) ])
  | Defines_only _ | Argument_loaded _ | Calls_defined | Other -> general ()

let assigned allocation blocks = List.map (fun { name; body; ends } -> { name; body = List.concat_map (placed allocation) body; ends }) blocks

let saved_registers allocation blocks =
  let used =
    List.concat_map
      (fun { name = _; body; ends = _ } -> List.concat_map (fun i -> let { reads; writes; float_reads = _; float_writes = _ } = uses i in virtuals_of (reads @ writes)) body)
      blocks
  in
  List.filter (fun home -> List.exists (fun v -> Allocation.integer allocation v = In_register home) used) pool

let entered prologue body =
  let ends = match body with { name; body = _; ends = _ } :: _ -> Falls_into name | [] -> Falls_off in
  { name = Prologue; body = prologue; ends } :: body

let kava_function f =
  let code = unread_dropped (reads_forwarded (select f)) in
  let allocation = allocate code in
  let homes = saved_registers allocation code in
  let frame = { (Allocation.frame allocation) with saved = List.length homes } in
  let saved = List.mapi (fun j home -> (saved_at frame j, home)) homes in
  let body = assigned allocation code in
  let prologue =
    [ Enter_frame (Stack_bytes.of_int (frame_bytes frame)) ]
    @ List.map (fun (s, home) -> Store (s, home_reg home)) saved
    @ [ Inc Rbx; Cmp_imm (Rbx, imm Vocabulary.depth_limit); Trap_if (Greater, Vocabulary.Call_too_deep) ]
  in
  let epilogue = [ Dec Rbx ] @ List.map (fun (s, home) -> Load (home_reg home, s)) saved @ [ Leave_frame; Ret ] in
  entered prologue body @ [ { name = Epilogue; body = epilogue; ends = Falls_off } ]

let function_index = function Lower.Valued { id; parameters = _; body = _ } -> Lower.Func.index id | Lower.Void { id; parameters = _; body = _ } -> Lower.Func.index id

module Routine_code = struct
  let machine_rax = Rax
  let machine_rcx = Rcx
  let machine_rdx = Rdx
  let machine_rsi = Rsi
  let machine_rdi = Rdi

  type register = Rax | Rcx | Rdx | Rsi | Rdi
  type no_xmm = |

  let reg = function Rax -> machine_rax | Rcx -> machine_rcx | Rdx -> machine_rdx | Rsi -> machine_rsi | Rdi -> machine_rdi
  let no_xmm (x : no_xmm) = match x with _ -> .
  let machine code = blocks_of (List.map (step_mapped reg no_xmm) code)
  let instructions code : machine list = List.map (mapped reg no_xmm) code
  let exit_with code = [ Mov_imm (Rax, 60L); Mov_imm (Rdi, Int64.of_int code); Syscall ]

  let write_text stream text =
    [ Mov_imm (Rax, 1L); Mov_imm (Rdi, stream_fd stream); Lea_message (Rsi, text); Mov_imm (Rdx, Int64.of_int (String.length text)); Syscall ]

let digits (signedness, channel) =
  let start =
    match channel with
    | Out Vocabulary.Newline -> [ Dec Rsi; Mov_imm (Rdx, 10L); Store_byte (Rsi, 0, Rdx) ]
    | Out Vocabulary.Same_line | Diagnostic -> []
  in
  let digit_loop =
    match signedness with
    | Vocabulary.Signed ->
        marking Digit_loop [ Cqo; Idiv Rcx; Test (Rdx, Rdx); Jump (Not_negative, Digit_positive); Neg Rdx ]
        @ marking Digit_positive
            [ Add_imm (Rdx, imm 48); Dec Rsi; Store_byte (Rsi, 0, Rdx); Test (Rax, Rax); Jump (Not_zero, Digit_loop); Test (Rdi, Rdi); Jump (Not_negative, Positive);
              Dec Rsi; Mov_imm (Rdx, 45L); Store_byte (Rsi, 0, Rdx) ]
        @ [ Mark Positive ]
    | Vocabulary.Unsigned ->
        marking Digit_loop [ Zero Rdx; Div Rcx; Add_imm (Rdx, imm 48); Dec Rsi; Store_byte (Rsi, 0, Rdx); Test (Rax, Rax); Jump (Not_zero, Digit_loop) ]
  in
  ops
    ([ Grow_stack (Stack_bytes.of_int buffer_bytes); Lea_stack (Rsi, buffer_bytes) ]
    @ start
    @ (match signedness with Vocabulary.Signed -> [ Mov (Rdi, Rax) ] | Vocabulary.Unsigned -> [])
    @ [ Mov_imm (Rcx, 10L) ])
  @ digit_loop
  @ ops
      [ Lea_stack (Rdx, buffer_bytes); Sub (Rdx, Rsi); Mov_imm (Rax, 1L); Mov_imm (Rdi, stream_fd (stream_of channel)); Syscall;
        Shrink_stack (Stack_bytes.of_int buffer_bytes); Ret ]



let limb_bytes_of_any_f64 = 720
let digit_bytes_of_any_f64 = 832
let text_bytes_of_any_f64 = 48

let f64_text =
  let digits_at = limb_bytes_of_any_f64 in
  let slot k = limb_bytes_of_any_f64 + digit_bytes_of_any_f64 + (8 * k) in
  let count = slot 0 and shift = slot 1 and n = slot 2 and factor = slot 3 and stop = slot 4 in
  let exponent = slot 5 and text = slot 6 and chunk = slot 7 and frame = slot 8 in
  let billion = 1_000_000_000L in
  let fraction_mask = 0xFFFFFFFFFFFFFL in
  let go condition label = Jump (condition, Printed label) in
  let printed_at label instrs = marking (Printed label) instrs in
  let put c = [ Mov_imm (Rdx, Int64.of_int (Char.code c)); Store_byte (Rsi, 0, Rdx); Inc Rsi ] in
  let put_text s = List.concat_map put (List.init (String.length s) (String.get s)) in
  ops
    ([ Grow_stack (Stack_bytes.of_int frame); Mov (Rdi, Rax) ]
    @ [ Mov_imm (Rcx, 0x7FF0000000000000L); Mov (Rdx, Rdi); And (Rdx, Rcx); Cmp (Rdx, Rcx); go Not_zero Finite ]
    @ [ Mov_imm (Rcx, fraction_mask); Test (Rdi, Rcx); go Not_zero Not_a_number ]
    @ [ Test (Rdi, Rdi); go Not_negative Infinite ]
    @ put '-')
  @ printed_at Infinite (put_text "inf" @ [ go Always Finished ])
  @ printed_at Not_a_number (put_text "nan" @ [ go Always Finished ])
  @ printed_at Finite ([ Test (Rdi, Rdi); go Not_negative Positive_value ] @ put '-')
  @ printed_at Positive_value ([ Mov_imm (Rcx, Int64.max_int); And (Rdi, Rcx); Test (Rdi, Rdi); go Not_zero Nonzero ] @ put_text "0.0000000000000000e+00" @ [ go Always Finished ])
  @ printed_at Nonzero [ Mov (Rax, Rdi); Shr_imm (Rax, 52); Mov_imm (Rcx, fraction_mask); And (Rdi, Rcx); Test (Rax, Rax); go Not_zero Normal; Mov_imm (Rax, -1074L); go Always Scaled ]
  @ printed_at Normal [ Mov_imm (Rcx, 0x10000000000000L); Or (Rdi, Rcx); Sub_imm (Rax, imm 1075) ]
  @ printed_at Scaled
      [ Test (Rax, Rax); go Not_negative Doubling; Neg Rax; Store_stack (count, Rax); Store_stack (shift, Rax); Mov_imm (Rcx, 5L); Store_stack (factor, Rcx); go Always Factor_chosen ]
  @ printed_at Doubling [ Store_stack (count, Rax); Zero Rcx; Store_stack (shift, Rcx); Mov_imm (Rcx, 2L); Store_stack (factor, Rcx) ]
  @ printed_at Factor_chosen
      [ Store_stack (text, Rsi); Mov (Rax, Rdi); Zero Rdx; Mov_imm (Rcx, billion); Div Rcx; Zero Rdi; Store_limb (Rdi, Rdx); Inc Rdi; Store_limb (Rdi, Rax);
        Mov_imm (Rax, 2L); Store_stack (n, Rax) ]
  @ printed_at Scale_loop [ Load_stack (Rax, count); Test (Rax, Rax); go Equal Scale_done; Dec Rax; Store_stack (count, Rax); Zero Rdi; Zero Rsi ]
  @ printed_at Limb_loop
      [ Load_stack (Rax, n); Cmp (Rdi, Rax); go Above_or_equal Limb_done; Load_limb (Rax, Rdi); Load_stack (Rcx, factor); Mul Rcx; Add (Rax, Rsi); Zero Rdx;
        Mov_imm (Rcx, billion); Div Rcx; Store_limb (Rdi, Rdx); Mov (Rsi, Rax); Inc Rdi; go Always Limb_loop ]
  @ printed_at Limb_done [ Test (Rsi, Rsi); go Equal Scale_loop; Store_limb (Rdi, Rsi); Inc Rdi; Store_stack (n, Rdi); go Always Scale_loop ]
  @ printed_at Scale_done [ Lea_stack (Rsi, digits_at); Mov_imm (Rax, 48L); Store_byte (Rsi, 0, Rax); Inc Rsi; Load_stack (Rdi, n) ]
  @ printed_at Digit_limb [ Test (Rdi, Rdi); go Equal Digits_done; Dec Rdi; Load_limb (Rax, Rdi); Store_stack (chunk, Rsi); Add_imm (Rsi, imm 9) ]
  @ printed_at Digit_byte
      [ Dec Rsi; Zero Rdx; Mov_imm (Rcx, 10L); Div Rcx; Add_imm (Rdx, imm 48); Store_byte (Rsi, 0, Rdx); Load_stack (Rcx, chunk); Cmp (Rsi, Rcx); go Not_zero Digit_byte;
        Add_imm (Rsi, imm 9); go Always Digit_limb ]
  @ printed_at Digits_done [ Store_stack (stop, Rsi); Mov_imm (Rcx, 20L); Mov_imm (Rax, 48L) ]
  @ printed_at Padding [ Store_byte (Rsi, 0, Rax); Inc Rsi; Dec Rcx; go Not_zero Padding; Lea_stack (Rsi, digits_at + 1) ]
  @ printed_at Leading [ Load_byte (Rax, Rsi, 0); Cmp_imm (Rax, imm 48); go Not_zero Led; Inc Rsi; go Always Leading ]
  @ printed_at Led
      [ Load_byte (Rax, Rsi, 17); Cmp_imm (Rax, imm 53); go Below Rounded; go Above Round_up; Load_byte (Rdi, Rsi, 16); And_imm (Rdi, imm 1); Mov (Rcx, Rsi);
        Add_imm (Rcx, imm 18); Load_stack (Rdx, stop) ]
  @ printed_at Sticky [ Cmp (Rcx, Rdx); go Above_or_equal Sticky_done; Load_byte (Rax, Rcx, 0); Cmp_imm (Rax, imm 48); go Not_zero Round_up; Inc Rcx; go Always Sticky ]
  @ printed_at Sticky_done [ Test (Rdi, Rdi); go Equal Rounded ]
  @ printed_at Round_up [ Mov (Rcx, Rsi); Add_imm (Rcx, imm 16) ]
  @ printed_at Carry [ Load_byte (Rax, Rcx, 0); Cmp_imm (Rax, imm 57); go Not_zero Carried; Mov_imm (Rax, 48L); Store_byte (Rcx, 0, Rax); Dec Rcx; go Always Carry ]
  @ printed_at Carried [ Inc Rax; Store_byte (Rcx, 0, Rax); Cmp (Rcx, Rsi); go Above_or_equal Rounded; Mov (Rsi, Rcx) ]
  @ printed_at Rounded
      ([ Load_stack (Rax, stop); Sub (Rax, Rsi); Dec Rax; Load_stack (Rcx, shift); Sub (Rax, Rcx); Store_stack (exponent, Rax); Mov (Rdi, Rsi); Load_stack (Rsi, text);
         Load_byte (Rax, Rdi, 0); Store_byte (Rsi, 0, Rax); Inc Rsi ]
      @ put '.'
      @ [ Inc Rdi; Mov_imm (Rcx, 16L) ])
  @ printed_at Copying
      ([ Load_byte (Rax, Rdi, 0); Store_byte (Rsi, 0, Rax); Inc Rsi; Inc Rdi; Dec Rcx; go Not_zero Copying ]
      @ put 'e'
      @ [ Load_stack (Rax, exponent); Test (Rax, Rax); go Not_negative Exponent_positive; Neg Rax ]
      @ put '-'
      @ [ go Always Exponent_signed ])
  @ printed_at Exponent_positive (put '+')
  @ printed_at Exponent_signed
      [ Cmp_imm (Rax, imm 100); go Below Small_exponent; Zero Rdx; Mov_imm (Rcx, 100L); Div Rcx; Add_imm (Rax, imm 48); Store_byte (Rsi, 0, Rax); Inc Rsi; Mov (Rax, Rdx) ]
  @ printed_at Small_exponent
      [ Zero Rdx; Mov_imm (Rcx, 10L); Div Rcx; Add_imm (Rax, imm 48); Store_byte (Rsi, 0, Rax); Inc Rsi; Add_imm (Rdx, imm 48); Store_byte (Rsi, 0, Rdx); Inc Rsi ]
  @ printed_at Finished [ Shrink_stack (Stack_bytes.of_int frame); Ret ]

let print_f64 channel =
  let ending =
    match channel with
    | Out Vocabulary.Newline -> [ Mov_imm (Rdx, 10L); Store_byte (Rsi, 0, Rdx); Inc Rsi ]
    | Out Vocabulary.Same_line | Diagnostic -> []
  in
  ops
    ([ Grow_stack (Stack_bytes.of_int text_bytes_of_any_f64); Lea_stack (Rsi, 0); Call (Routine F64_text) ]
    @ ending
    @ [ Mov (Rdx, Rsi); Lea_stack (Rsi, 0); Sub (Rdx, Rsi); Mov_imm (Rax, 1L); Mov_imm (Rdi, stream_fd (stream_of channel)); Syscall;
        Shrink_stack (Stack_bytes.of_int text_bytes_of_any_f64); Ret ])

let push_routine w =
  ops
  [ Load_global (Rcx, Heap_used); Add_imm (Rcx, imm (width_bytes w)); Store_global (Heap_used, Rcx);
    Cmp_imm (Rcx, imm Vocabulary.heap_budget_bytes); Trap_if (Above, Vocabulary.Out_of_memory);
    Push Rax; Load_memory (Rax, Length_at Rdx); Cmp_memory (Rax, Capacity_at Rdx); Jump (Below, Push_room);
    Mov_imm (Rax, brk); Zero Rdi; Syscall; Mov (Rsi, Rax);
    Load_memory (Rdi, Capacity_at Rdx); Mov_imm (Rcx, Int64.of_int (2 * width_bytes w)); Imul (Rdi, Rcx); Add_imm (Rdi, imm 7); And_imm (Rdi, imm (-8)); Add (Rdi, Rsi);
    Mov_imm (Rax, brk); Syscall; Cmp (Rax, Rdi); Trap_if (Below, Vocabulary.Machine_out_of_memory);
    Load_memory (Rdi, Elements_at Rdx); Zero Rcx ]
  @ marking Copying_elements
    [ Load_element { into = Rax; address = Indexed { elements = Rdi; index = By_register Rcx }; load = width_load w };
    Store_element { address = Indexed { elements = Rsi; index = By_register Rcx }; from = Rax; width = w }; Inc Rcx; Cmp_memory (Rcx, Length_at Rdx); Jump (Below, Copying_elements);
    Store_memory (Elements_at Rdx, Rsi); Load_memory (Rax, Capacity_at Rdx); Add (Rax, Rax); Store_memory (Capacity_at Rdx, Rax) ]
  @ marking Push_room
    [ Load_memory (Rcx, Length_at Rdx); Pop Rax;
    Load_memory (Rdi, Elements_at Rdx); Store_element { address = Indexed { elements = Rdi; index = By_register Rcx }; from = Rax; width = w }; Inc Rcx; Store_memory (Length_at Rdx, Rcx); Ret ]

let trap_routine trap = ops (write_text Stderr (Vocabulary.trap_text trap) @ exit_with (Vocabulary.trap_status trap))
let write_text_routine stream = ops [ Mov (Rsi, Rax); Mov_imm (Rax, 1L); Mov_imm (Rdi, stream_fd stream); Syscall; Ret ]
let expect_failed = ops (exit_with Vocabulary.failure_status)
end

let outputs =
  Vocabulary.listed (function Out Vocabulary.Newline -> Some (Out Vocabulary.Same_line) | Out Vocabulary.Same_line -> Some Diagnostic | Diagnostic -> None) (Out Vocabulary.Newline)

let channels = List.concat_map (fun channel -> List.map (fun signedness -> (signedness, channel)) Vocabulary.signednesses) outputs

let assembled { Lower.functions; main; globals } =
  let code = unread_dropped (reads_forwarded (select_main main)) in
  let allocation = allocate code in
  {
    blocks =
      [
        ( Main,
          entered [ Enter_main_frame (Stack_bytes.of_int (frame_bytes (Allocation.frame allocation))); Zero Rbx ] (assigned allocation code)
          @ [ { name = Epilogue; body = Routine_code.instructions (Routine_code.exit_with 0); ends = Falls_off } ] );
      ]
      @ List.map (fun c -> (Entry (Routine (Digits c)), Routine_code.machine (Routine_code.digits c))) channels
      @ List.map (fun t -> (Entry (Routine (Trap t)), Routine_code.machine (Routine_code.trap_routine t))) Vocabulary.traps
      @ List.map (fun w -> (Entry (Routine (Array_push w)), Routine_code.machine (Routine_code.push_routine w))) widths
      @ List.map (fun f -> (Entry (Defined (function_index f)), kava_function f)) functions
      @ [ (Entry (Routine F64_text), Routine_code.machine Routine_code.f64_text) ]
      @ List.map (fun c -> (Entry (Routine (Print_f64 c)), Routine_code.machine (Routine_code.print_f64 c))) outputs
      @ List.map (fun stream -> (Entry (Routine (Write_text stream)), Routine_code.machine (Routine_code.write_text_routine stream))) [ Stdout; Stderr ]
      @ [ (Entry (Routine Expect_failed), Routine_code.machine Routine_code.expect_failed) ];
    globals;
    arrays = array_rooms main;
  }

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

module Erratum = struct
  let line = 32
  let touches at length = at / line <> (at + length - 1) / line || (at + length) mod line = 0
  let padding ~at length = if touches at length then line - (at mod line) else 0
  let wrapped n = ((n mod line) + line) mod line

  let shift ~top units =
    let forbidden = Array.make line false in
    List.iter
      (fun (offset, length) ->
        for k = 0 to min length line - 1 do
          forbidden.(wrapped (line - 1 - k - top - offset)) <- true
        done)
      units;
    let rec first s = if s >= line then None else if forbidden.(s) then first (s + 1) else Some s in
    first 0
end

let base = 0x400000
let page = 0x1000

let nop_table =
  [| "\x90"; "\x66\x90"; "\x0f\x1f\x00"; "\x0f\x1f\x40\x00"; "\x0f\x1f\x44\x00\x00"; "\x66\x0f\x1f\x44\x00\x00"; "\x0f\x1f\x80\x00\x00\x00\x00";
     "\x0f\x1f\x84\x00\x00\x00\x00\x00"; "\x66\x0f\x1f\x84\x00\x00\x00\x00\x00" |]

let rec nops n =
  if n <= 0 then ""
  else
    let k = min n (Array.length nop_table) in
    nop_table.(k - 1) ^ nops (n - k)

type flow = Sets_fusible_flags | Branches_on_flags | Transfers | Falls_through

let flow = function
  | Cmp _ | Cmp_imm _ | Cmp_memory _ | Test _ | Add _ | Sub _ | And _ | Add_imm _ | Sub_imm _ | And_imm _ | Add32 _ | Sub32 _ | Inc _ | Dec _ | Grow_stack _ | Shrink_stack _ | Enter_frame _
  | Enter_main_frame _ ->
      Sets_fusible_flags
  | Jump ((Overflow | Equal | Not_zero | Not_negative | Greater_or_equal | Greater | Less | Below | Above_or_equal | Less_or_equal | Above | Below_or_equal | Parity), _) | Trap_if ((Overflow | Equal | Not_zero | Not_negative | Greater_or_equal | Greater | Less | Below | Above_or_equal | Less_or_equal | Above | Below_or_equal | Parity), _) -> Branches_on_flags
  | Jump (Always, _) | Trap_if (Always, _) | Jump_equality _ | Call _ | Ret -> Transfers
  | Mov_imm _ | Mov _ | Load _ | Load_argument _ | Store _ | Load_xmm _ | Store_xmm _ | Movsd _ | Imul _ | Imul_imm _ | Cmov _ | Mul32 _ | Zero _ | Neg _ | Cqo
  | Idiv _ | Mul _ | Div _ | Push _ | Pop _ | Lea_stack _ | Load_stack _ | Lea_message _ | Load_global _ | Store_global _ | Lea_array _ | Lea_elements _
  | Load_memory _ | Store_memory _ | Load_element _ | Store_element _ | Load_f64_element _ | Store_f64_element _ | Syscall | Movq_to_xmm _ | Movq_from_xmm _ | Addsd _
  | Subsd _ | Mulsd _ | Divsd _ | Sqrtsd _ | Ucomisd _ | Cvtsi2sd _ | Roundsd _ | Cvttsd2si _ | Shr_imm _ | Or _ | Xor _ | Store_stack _ | Load_limb _ | Store_limb _
  | Load_byte _ | Store_byte _ | Leave_frame ->
      Falls_through

type encoded = { labels : label list; flow : flow; before : string; patch : patch; after : string }

let length { before; patch; after; labels = _; flow = _ } = String.length before + hole_size patch + String.length after

let lines blocks =
  let blocks = Array.of_list blocks in
  let silent { name = _; body; ends } =
    match (body, ends) with
    | [], (Falls_into _ | Falls_off) -> true
    | [], (Jumps_to _ | Branches _ | Returns) | _ :: _, (Falls_into _ | Falls_off | Jumps_to _ | Branches _ | Returns) -> false
  in
  let rec ahead k = if k >= Array.length blocks then [] else blocks.(k).name :: (if silent blocks.(k) then ahead (k + 1) else []) in
  let falls k l = List.mem l (ahead (k + 1)) in
  let leaving k = function
    | Jumps_to l -> if falls k l then [] else [ Jump (Always, l) ]
    | Returns -> if falls k Epilogue then [] else [ Jump (Always, Epilogue) ]
    | Branches (On_condition c, l) -> [ Jump (c, l) ]
    | Branches (On_equality e, l) -> [ Jump_equality (e, l) ]
    | Falls_into _ | Falls_off -> []
  in
  let pending = ref [] and found = ref [] and count = ref 0 in
  let spans = Array.make (Array.length blocks) (0, 0) in
  Array.iteri
    (fun k { name; body; ends } ->
      let first = !count in
      pending := name :: !pending;
      List.iter
        (fun i ->
          found := (List.rev !pending, i) :: !found;
          pending := [];
          incr count)
        (body @ leaving k ends);
      spans.(k) <- (first, !count))
    blocks;
  let line_loops = List.map (fun (top, latch) -> (fst spans.(top), snd spans.(latch) - 1)) (back_edges blocks) in
  (List.rev !found, List.rev !pending, line_loops)

let encoded reach (labels, i) =
  let before, patch, after = instruction reach i in
  { labels; flow = flow i; before; patch; after }

type piece = Instruction of encoded | Padding of string

let transfers i = match i.flow with Branches_on_flags | Transfers -> true | Sets_fusible_flags | Falls_through -> false
let sets_fusible_flags i = match i.flow with Sets_fusible_flags -> true | Branches_on_flags | Transfers | Falls_through -> false
let branches_on_flags i = match i.flow with Branches_on_flags -> true | Sets_fusible_flags | Transfers | Falls_through -> false

type erratum_unit = Alone of encoded | Fused of encoded * encoded

let unit_instructions = function Alone i -> [ i ] | Fused (flags, jump) -> [ flags; jump ]
let unit_length u = List.fold_left (fun total i -> total + length i) 0 (unit_instructions u)
let unit_transfers = function Alone i -> transfers i | Fused (_, _) -> true

let rec erratum_units = function
  | [] -> []
  | flags :: jump :: rest when sets_fusible_flags flags && branches_on_flags jump -> Fused (flags, jump) :: erratum_units rest
  | i :: rest -> Alone i :: erratum_units rest

type loop = { top : int; last : int }
type placed_block = { block_end : int; pieces : piece list; loop_spans : (int * int) list; ends : int array }

let unit_owners units =
  let owners = ref [] in
  Array.iteri (fun k u -> List.iter (fun _ -> owners := k :: !owners) (unit_instructions u)) units;
  Array.of_list (List.rev !owners)

let unit_loops owners line_loops =
  let closed = Hashtbl.create 16 in
  List.iter
    (fun (top, last) ->
      let top = owners.(top) and last = owners.(last) in
      match Hashtbl.find_opt closed top with Some later when later >= last -> () | Some _ | None -> Hashtbl.replace closed top last)
    line_loops;
  List.sort (fun a b -> compare a.last b.last) (Hashtbl.fold (fun top last loops -> { top; last } :: loops) closed [])

type hole = Plain | Displaced_8 of Imm32.signed_byte | Displaced_32 of int | Outside_32 of outside
type laid = Laid_padding of string | Laid of { before : string; hole : hole; after : string }
type resolution = Resolved of hole | Too_far

let laid_length = function
  | Laid_padding bytes -> String.length bytes
  | Laid { before; hole; after } ->
      String.length before + (match hole with Plain -> 0 | Displaced_8 _ -> 1 | Displaced_32 _ | Outside_32 _ -> 4) + String.length after

let rec every_resolved = function
  | [] -> Some []
  | Resolved h :: rest -> Option.map (fun holes -> h :: holes) (every_resolved rest)
  | Too_far :: _ -> None

let jumps_off_lines code_at blocks =
  let block_placed at instructions line_loops =
    let units = Array.of_list (erratum_units instructions) in
    let loops = unit_loops (unit_owners units) line_loops in
    let in_loop k = List.exists (fun { top; last } -> top <= k && k <= last) loops in
    let innermost { top; last } = not (List.exists (fun inner -> top < inner.top && inner.top <= last) loops) in
    let rec jump_units last offset k =
      if k > last then []
      else
        let rest = jump_units last (offset + unit_length units.(k)) (k + 1) in
        if unit_transfers units.(k) then (offset, unit_length units.(k)) :: rest else rest
    in
    let own_padding at k = if unit_transfers units.(k) && in_loop k then Erratum.padding ~at:(code_at + at) (unit_length units.(k)) else 0 in
    let padding at k =
      match List.find_opt (fun loop -> loop.top = k) loops with
      | Some loop when innermost loop -> (
          match Erratum.shift ~top:(code_at + at) (jump_units loop.last 0 k) with Some s -> s | None -> own_padding at k)
      | Some _ | None -> own_padding at k
    in
    let starts = Array.make (Array.length units) 0 in
    let ends = ref [] in
    let rec placed at k pieces =
      if k >= Array.length units then (at, List.rev pieces)
      else
        let p = padding at k in
        starts.(k) <- at + p;
        let pieces = if p > 0 then Padding (nops p) :: pieces else pieces in
        let after =
          List.fold_left
            (fun at i ->
              ends := (at + length i) :: !ends;
              at + length i)
            (at + p) (unit_instructions units.(k))
        in
        placed after (k + 1) (List.rev_append (List.map (fun i -> Instruction i) (unit_instructions units.(k))) pieces)
    in
    let at, pieces = placed at 0 [] in
    { block_end = at; pieces; loop_spans = List.map (fun { top; last } -> (starts.(top), starts.(last) + unit_length units.(last))) loops; ends = Array.of_list (List.rev !ends) }
  in
  let block_settled at blocks =
    let found, trailing, line_loops = lines blocks in
    let machines = Array.of_list found in
    let as_short = Array.map (encoded Short) machines and as_near = Array.map (encoded Near) machines in
    let rec settled reaches =
      let chosen = Array.mapi (fun k reach -> match reach with Short -> as_short.(k) | Near -> as_near.(k)) reaches in
      let placed = block_placed at (Array.to_list chosen) line_loops in
      let label_at = Hashtbl.create 16 in
      Array.iteri (fun k i -> List.iter (fun l -> Hashtbl.replace label_at l (placed.ends.(k) - length i)) i.labels) chosen;
      List.iter (fun l -> Hashtbl.replace label_at l placed.block_end) trailing;
      let resolution k { patch; labels = _; flow = _; before = _; after = _ } =
        match patch with
        | No_patch -> Resolved Plain
        | Rel32 (Outside o) -> Resolved (Outside_32 o)
        | Rel32 (Inner l) -> Resolved (Displaced_32 (Hashtbl.find label_at l - placed.ends.(k)))
        | Rel8 l -> ( match Imm32.signed_byte (imm (Hashtbl.find label_at l - placed.ends.(k))) with Some d -> Resolved (Displaced_8 d) | None -> Too_far)
      in
      let resolutions = Array.mapi resolution chosen in
      match every_resolved (Array.to_list resolutions) with
      | Some holes ->
          let holes = Array.of_list holes in
          let k = ref 0 in
          let laid =
            List.map
              (function
                | Padding bytes -> Laid_padding bytes
                | Instruction { before; after; patch = _; labels = _; flow = _ } ->
                    let hole = holes.(!k) in
                    incr k;
                    Laid { before; hole; after })
              placed.pieces
          in
          (placed.block_end, laid, placed.loop_spans)
      | None -> settled (Array.mapi (fun k reach -> match resolutions.(k) with Too_far -> Near | Resolved _ -> reach) reaches)
    in
    settled (Array.make (Array.length machines) Short)
  in
  let _, placed, loops =
    List.fold_left
      (fun (at, placed, loops) (entry, blocks) ->
        let at, laid, block_loops = block_settled at blocks in
        (at, (entry, laid) :: placed, List.rev_append block_loops loops))
      (0, [], []) blocks
  in
  (List.rev placed, List.rev loops)

type image = { image : string; loops : (int * int) list; traps : int list }

let texts_of pieces =
  List.concat_map
    (function
      | Laid { hole = Outside_32 (Message text); before = _; after = _ } -> [ text ]
      | Laid { hole = Outside_32 (Callee _ | Global_slot _ | Array_place _ | Element_place _) | Plain | Displaced_8 _ | Displaced_32 _; before = _; after = _ }
      | Laid_padding _ ->
          [])
    pieces

let message_rank = function
  | Entry (Routine (Trap _)) -> 0
  | Main -> 1
  | Entry (Defined _) -> 2
  | Entry (Routine (Digits _ | Array_push _ | F64_text | Print_f64 _ | Write_text _ | Expect_failed)) -> 3

let distinct texts = List.fold_left (fun found text -> if List.mem text found then found else found @ [ text ]) [] texts

let messages_of encoded =
  distinct (List.concat_map (fun rank -> List.concat_map (fun (entry, pieces) -> if message_rank entry = rank then texts_of pieces else []) encoded) [ 0; 1; 2; 3 ])

let encode { blocks; globals; arrays } =
  let array_starts = Hashtbl.create 8 in
  let memory =
    List.fold_left
      (fun at (k, { width = w; slots }) ->
        Hashtbl.replace array_starts k at;
        (at + header_bytes + (width_bytes w * slots) + 7) / 8 * 8)
      (8 * (globals + 1)) arrays
  in
  let segments = if memory = 0 then 1 else 2 in
  let headers = 64 + (56 * segments) in
  let code_at = base + headers in
  let encoded, loops = jumps_off_lines code_at blocks in
  let messages = messages_of encoded in
  let length pieces = List.fold_left (fun total piece -> total + laid_length piece) 0 pieces in
  let starts = Hashtbl.create 64 in
  let code_end =
    List.fold_left
      (fun at (entry, pieces) ->
        Hashtbl.replace starts entry at;
        at + length pieces)
      0 encoded
  in
  let placed = Hashtbl.create 64 in
  ignore
    (List.fold_left
       (fun at text ->
         Hashtbl.replace placed text at;
         at + String.length text)
       code_end messages);
  let total = headers + code_end + String.length (String.concat "" messages) in
  let globals_at = (total + page - 1) / page * page in
  let code = Buffer.create 4096 in
  let rec locate = function
    | Callee callee -> Hashtbl.find starts (Entry callee)
    | Message t -> Hashtbl.find placed t
    | Global_slot Heap_used -> globals_at - headers
    | Global_slot (Global k) -> globals_at - headers + (8 * (k + 1))
    | Array_place k -> globals_at - headers + Hashtbl.find array_starts k
    | Element_place { array; displacement } -> locate (Array_place array) + header_bytes + displacement
  in
  List.iter
    (fun (_, pieces) ->
      List.iter
        (function
          | Laid_padding bytes -> Buffer.add_string code bytes
          | Laid { before; hole; after } ->
              Buffer.add_string code before;
              (match hole with
              | Plain -> ()
              | Displaced_8 d -> Buffer.add_uint8 code (Imm32.signed_byte_bits d)
              | Displaced_32 d -> Buffer.add_int32_le code (Int32.of_int d)
              | Outside_32 o -> Buffer.add_int32_le code (Int32.of_int (locate o - (Buffer.length code + 4 + String.length after))));
              Buffer.add_string code after)
        pieces)
    encoded;
  List.iter (fun text -> Buffer.add_string code text) messages;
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
  u16 segments;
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
  u64 page;
  if segments = 2 then (
    u32 1;
    u32 6;
    u64 0;
    u64 (base + globals_at);
    u64 (base + globals_at);
    u64 0;
    u64 memory;
    u64 page);
  Buffer.add_buffer elf code;
  {
    image = Buffer.contents elf;
    loops = List.map (fun (top, after) -> (code_at + top, code_at + after)) loops;
    traps = List.map (fun t -> code_at + locate (Callee (Routine (Trap t)))) Vocabulary.traps;
  }

let hoisting = Lower.Per_range
let run program = (encode (assembled program)).image
let loops program = (encode (assembled program)).loops
let traps program = (encode (assembled program)).traps

