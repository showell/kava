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
  | Loop_next of int
  | Divides of int
  | Divided of int
  | Passed of int
  | Held_true of int
  | Held_false of int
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

let made_into r = function Constant bits -> Mov_imm (r, bits) | Inline_elements k -> Lea_elements (r, k)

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
