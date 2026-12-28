module Imm32 : sig
  type t

  val of_int : int -> t
  val of_bits : Int64.t -> t option
  val to_int32 : t -> Int32.t
  val to_int64 : t -> Int64.t
end = struct
  type t = Int32.t

  let of_bits bits = if Int64.compare bits (-2147483648L) >= 0 && Int64.compare bits 2147483647L <= 0 then Some (Int64.to_int32 bits) else None
  let of_int n = match of_bits (Int64.of_int n) with Some n -> n | None -> invalid_arg "Imm32.of_int: not a 32-bit immediate"
  let to_int32 n = n
  let to_int64 = Int64.of_int32
end

let imm = Imm32.of_int

type reg = Rax | Rcx | Rdx | Rbx | Rsp | Rbp | Rsi | Rdi | R8 | R9 | R10 | R11 | R12 | R13 | R14 | R15
type channel = Out of Vocabulary.ending | Diagnostic
type stream = Stdout | Stderr
type width = One | Four | Eight
type room = { width : width; slots : int }
type routine = Digits of (Vocabulary.signedness * channel) | Trap of Vocabulary.trap | Array_push of width | F64_text | Print_f64 of channel
type callee = Routine of routine | Defined of int
type label =
  | Digit_loop
  | Digit_positive
  | Positive
  | Push_room
  | Otherwise of int
  | Joined of int
  | Loop_region of int
  | Loop_top of int
  | Loop_exit of int
  | Divides of int
  | Divided of int
  | Passed of int
  | Held_true of int
  | Unhalved of int
  | Converted of int
  | Printed of printing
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
type global_slot = Global of int
type memory = Length_at of reg | Capacity_at of reg | Elements_at of reg
type elements = Hoisted of { slot : slot; pointer : reg } | Hoisted_home of reg | Behind_header of { header : reg; pointer : reg }

type instr =
  | Mov_imm of reg * Int64.t
  | Mov of reg * reg
  | Load of reg * slot
  | Load_argument of reg * int
  | Store of slot * reg
  | Load_global of reg * global_slot
  | Store_global of global_slot * reg
  | Lea_array of reg * int
  | Load_memory of reg * memory
  | Store_memory of memory * reg
  | Cmp_memory of reg * memory
  | Load_element of { into : reg; elements : elements; index : reg; load : load }
  | Store_element of { elements : elements; index : reg; from : reg; width : width }
  | Load_f64_element of { into : xmm; elements : elements; index : reg }
  | Store_f64_element of { elements : elements; index : reg; from : xmm }
  | Copy_elements of { header : reg; block : reg; pointer : reg; counter : reg; value : reg; width : width }
  | Add of reg * reg
  | Sub of reg * reg
  | Imul of reg * reg
  | Imul_imm of reg * Imm32.t
  | Cmov of condition * reg * reg
  | Add32 of reg * reg
  | Sub32 of reg * reg
  | Mul32 of reg
  | Add_imm of reg * Imm32.t
  | Sub_imm of reg * Imm32.t
  | And_imm of reg * Imm32.t
  | Cmp of reg * reg
  | Cmp_imm of reg * Imm32.t
  | Test of reg * reg
  | Zero of reg
  | Inc of reg
  | Dec of reg
  | Neg of reg
  | Cqo
  | Idiv of reg
  | Mul of reg
  | Div of reg
  | Push of reg
  | Pop of reg
  | Store_dl_at_rsi
  | Lea_stack of reg * int
  | Load_stack of reg * int
  | Lea_message of reg * string
  | Jump of condition * label
  | Jump_equality of equality * label
  | Trap_if of condition * Vocabulary.trap
  | Movq_to_xmm of xmm * reg
  | Movq_from_xmm of reg * xmm
  | Addsd of xmm * xmm
  | Subsd of xmm * xmm
  | Mulsd of xmm * xmm
  | Divsd of xmm * xmm
  | Sqrtsd of xmm * xmm
  | Ucomisd of xmm * xmm
  | Cvtsi2sd of xmm * reg
  | Roundsd of xmm * xmm
  | Cvttsd2si of reg * xmm
  | Shr_imm of reg * int
  | Or of reg * reg
  | Xor of reg * reg
  | And of reg * reg
  | Store_stack of int * reg
  | Load_limb of reg * reg
  | Store_limb of reg * reg
  | Load_byte of reg * reg * int
  | Store_byte of reg * int * reg
  | Here of label
  | Call of callee
  | Ret
  | Syscall

type context = { hoisted : (Check.some_held * slot) list; live : xmm list; target : xmm; spare : xmm list }

type right_side = Into_rcx of instr list | Immediate of Imm32.t | Through_rax

type _ leaf =
  | Constant_leaf : Vocabulary.value -> Vocabulary.integer_valued leaf
  | F64_constant_leaf : Vocabulary.F64.t -> Vocabulary.f64_valued leaf
  | Read_leaf : 'k Check.Local.t -> 'k leaf
  | Global_leaf : 'k Check.Global.t -> 'k leaf
  | Length_leaf : 'h Check.held -> Vocabulary.integer_valued leaf
  | Proved_leaf : 'k Check.Proof.t -> 'k leaf

type _ shape =
  | Leaf : 'k leaf -> 'k shape
  | Called : { func : 'k Vocabulary.scalar Check.Func.t; arguments : Check.argument list } -> 'k shape
  | Indexed : { held : 'k Check.held; index : Vocabulary.integer_valued Check.arithmetic } -> 'k shape
  | Converted_from : Vocabulary.integer_valued Check.expr -> Vocabulary.f64_valued shape
  | Widened_from : Vocabulary.integer_valued Check.expr -> Vocabulary.integer_valued shape
  | Rounded_from : { argument : Vocabulary.f64_valued Check.expr; rounding : Vocabulary.rounding } -> Vocabulary.integer_valued shape
  | Negated_from : 'k Check.arithmetic -> 'k shape
  | Rooted : Vocabulary.f64_valued Check.expr -> Vocabulary.f64_valued shape
  | Chosen_from : { condition : Check.comparison; chosen : 'k Check.expr; otherwise : 'k Check.expr } -> 'k shape
type region = Function_wide | Within of int * region

type entry = Main | Entry of callee
type program = { blocks : (entry * instr list) list; messages : string list; globals : int; arrays : room list }
type place = Callee of callee | Inner of label | Message of string | Global_slot of global_slot | Array_place of int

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

let scalar_load : type k. k Vocabulary.scalar -> load = function
  | Vocabulary.Integer_scalar integer -> integer_load integer
  | Vocabulary.F64_scalar -> Eight_bytes

let slot local = Slot (Check.Frame_slot.index (Check.Local.frame_slot local))

let reference reg = function
  | Check.Local_held local -> Load (reg, Slot (Check.Frame_slot.index (Check.Array_local.frame_slot local)))
  | Check.Global_held global -> Lea_array (reg, Check.Array_global.index global)

let held_width : type k. k Check.held -> width =
 fun held -> scalar_width (Check.held_scalar held)

let load_element : type k. reg -> elements -> reg -> k Check.held -> instr =
 fun into elements index held ->
  Load_element { into; elements; index; load = scalar_load (Check.held_scalar held) }

let fresh hoisted = { hoisted; live = []; target = Xmm2; spare = [ Xmm3; Xmm4; Xmm5; Xmm6; Xmm7 ] }

let hoisted h held = List.find_map (fun (found, s) -> if Check.same_array found (Check.Some_held held) then Some s else None) h.hoisted

let within index held =
  [ reference Rdx held; Cmp_memory (index, Length_at Rdx); Trap_if (Above_or_equal, Vocabulary.Index_out_of_bounds) ]

let elements_after_within h held =
  match hoisted h held with Some s -> Hoisted { slot = s; pointer = Rdx } | None -> Behind_header { header = Rdx; pointer = Rdx }

let elements h held =
  match hoisted h held with
  | Some s -> ([], Hoisted { slot = s; pointer = Rdx })
  | None -> ([ reference Rdx held ], Behind_header { header = Rdx; pointer = Rdx })


let immediate_leaf : type k. k leaf -> Imm32.t option = function
  | Constant_leaf value -> Imm32.of_bits (Vocabulary.value_bits value)
  | F64_constant_leaf _ -> None
  | Read_leaf _ -> None
  | Global_leaf _ -> None
  | Length_leaf _ -> None
  | Proved_leaf _ -> None

let leaf : type k. reg -> context -> k leaf -> instr list =
 fun into h -> function
  | Constant_leaf value -> [ Mov_imm (into, Vocabulary.value_bits value) ]
  | F64_constant_leaf f -> [ Mov_imm (into, Vocabulary.F64.bits f) ]
  | Read_leaf local -> [ Load (into, slot local) ]
  | Global_leaf global -> [ Load_global (into, Global (Check.Global.index global)) ]
  | Length_leaf held -> [ reference Rdx held; Load_memory (into, Length_at Rdx) ]
  | Proved_leaf proof ->
      let held = Check.Proof.held proof in
      let header, source = elements h held in
      [ Load (Rcx, slot (Check.Proof.counter proof)) ]
      @ header
      @ [ load_element into source Rcx held ]

let shape : type k. k Check.operand -> k shape = function
  | Check.Constant value -> Leaf (Constant_leaf value)
  | Check.F64_constant f -> Leaf (F64_constant_leaf f)
  | Check.To_f64 argument -> Converted_from argument
  | Check.Widened { argument; wider = _ } -> Widened_from argument
  | Check.Rounded_to_i64 { argument; rounding } -> Rounded_from { argument; rounding }
  | Check.Negate negated -> Negated_from negated
  | Check.Sqrt argument -> Rooted argument
  | Check.Read local -> Leaf (Read_leaf local)
  | Check.Read_global global -> Leaf (Global_leaf global)
  | Check.Length held -> Leaf (Length_leaf held)
  | Check.Index_proved proof -> Leaf (Proved_leaf proof)
  | Check.Call { func; arguments } -> Called { func; arguments }
  | Check.Index { held; index } -> Indexed { held; index }
  | Check.Chosen { condition; chosen; otherwise } -> Chosen_from { condition; chosen; otherwise }

let rec operand : type k. context -> int -> k Check.operand -> instr list * int =
 fun h next o ->
  match shape o with
  | Leaf found -> (leaf Rax h found, next)
  | Called { func; arguments } -> invoke h next (Check.Func.index func) arguments
  | Indexed { held; index } ->
      let code, next = index_into_rcx h next index in
      (code @ within Rcx held @ [ load_element Rax (elements_after_within h held) Rcx held ], next)
  | Converted_from argument -> (
      let k = next in
      let code, next = expr h (next + 1) argument in
      match Check.expr_scalar argument with
      | Vocabulary.Integer_scalar Vocabulary.U64 ->
          ( code
            @ [ Test (Rax, Rax); Jump (Not_negative, Unhalved k); Mov (Rcx, Rax); Shr_imm (Rax, 1); And_imm (Rcx, imm 1); Or (Rax, Rcx);
                Cvtsi2sd (Xmm0, Rax); Addsd (Xmm0, Xmm0); Jump (Always, Converted k); Here (Unhalved k); Cvtsi2sd (Xmm0, Rax);
                Here (Converted k); Movq_from_xmm (Rax, Xmm0) ],
            next )
      | Vocabulary.Integer_scalar (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.I64) ->
          (code @ [ Cvtsi2sd (Xmm0, Rax); Movq_from_xmm (Rax, Xmm0) ], next))
  | Widened_from argument -> expr h next argument
  | Chosen_from { condition; chosen; otherwise } -> expr h next (Check.Choose { condition; chosen; otherwise })
  | Negated_from negated -> (
      let code, next = arithmetic h next negated in
      match Check.arithmetic_scalar negated with
      | Vocabulary.Integer_scalar integer -> (code @ [ Mov (Rcx, Rax); Zero Rax ] @ binary next integer Vocabulary.Subtract, next)
      | Vocabulary.F64_scalar -> (code @ [ Mov_imm (Rcx, Int64.min_int); Xor (Rax, Rcx) ], next))
  | Rounded_from { argument; rounding } ->
      let code, next = expr h next argument in
      let round = match rounding with Vocabulary.Ties_to_even -> [ Roundsd (Xmm0, Xmm0) ] | Vocabulary.Toward_zero -> [] in
      ( code
        @ [ Movq_to_xmm (Xmm0, Rax) ]
        @ round
        @ [ Mov_imm (Rcx, 0x43E0000000000000L); Movq_to_xmm (Xmm1, Rcx); Ucomisd (Xmm1, Xmm0); Trap_if (Below_or_equal, Vocabulary.No_i64);
            Mov_imm (Rcx, 0xC3E0000000000000L); Movq_to_xmm (Xmm1, Rcx); Ucomisd (Xmm0, Xmm1); Trap_if (Below, Vocabulary.No_i64); Cvttsd2si (Rax, Xmm0) ],
        next )
  | Rooted argument ->
      let code, next = expr h next argument in
      (code @ [ Movq_to_xmm (Xmm0, Rax); Sqrtsd (Xmm0, Xmm0); Movq_from_xmm (Rax, Xmm0) ], next)

and right_side : type k. context -> k Check.arithmetic -> right_side =
 fun h -> function
  | Check.Binary (operator, left, right) -> (
      match (Check.arithmetic_scalar left, left) with
      | Vocabulary.Integer_scalar integer, Check.Operand o -> (
          match (shape o, right_side h right, immediate_binary Rcx integer (operator : Vocabulary.integer_valued Vocabulary.operator)) with
          | Leaf found, Immediate n, Some applied -> Into_rcx (leaf Rcx h found @ applied n)
          | (Leaf _ | Called _ | Indexed _ | Widened_from _ | Rounded_from _ | Negated_from _ | Chosen_from _), (Immediate _ | Into_rcx _ | Through_rax), (Some _ | None) -> Through_rax)
      | Vocabulary.Integer_scalar _, Check.Binary _ -> Through_rax
      | Vocabulary.F64_scalar, (Check.Operand _ | Check.Binary _) -> Through_rax)
  | Check.Operand o -> (
      match shape o with
      | Leaf found -> ( match immediate_leaf found with Some n -> Immediate n | None -> Into_rcx (leaf Rcx h found))
      | Widened_from (Check.Arithmetic argument) -> right_side h argument
      | Called _ | Converted_from _ | Widened_from (Check.Choose _) | Chosen_from _ | Rounded_from _ | Negated_from _ | Rooted _ -> Through_rax
      | Indexed { held; index } -> (
          let loaded index_code =
            Into_rcx (index_code @ within Rcx held @ [ load_element Rcx (elements_after_within h held) Rcx held ])
          in
          match right_side h index with
          | Into_rcx code -> loaded code
          | Immediate n -> loaded [ Mov_imm (Rcx, Imm32.to_int64 n) ]
          | Through_rax -> Through_rax))

and pair next left side right =
  match side with
  | Into_rcx code -> (left @ code, next)
  | Immediate n -> (left @ [ Mov_imm (Rcx, Imm32.to_int64 n) ], next)
  | Through_rax ->
      let code, next = right next in
      (left @ [ Push Rax ] @ code @ [ Mov (Rcx, Rax); Pop Rax ], next)

and argument h next = function
  | Check.Scalar_argument { parameter = _; value } -> expr h next value
  | Check.Array_argument { parameter = _; array } -> array_expr h next array

and array_expr : type k. context -> int -> k Check.array_expr -> instr list * int =
 fun h next -> function
  | Check.Held held -> ([ reference Rax held ], next)
  | Check.Choose_held { condition; chosen; otherwise } ->
      let k = next in
      let test, next = unless h (next + 1) condition (Otherwise k) in
      let chosen, next = array_expr h next chosen in
      let otherwise, next = array_expr h next otherwise in
      (branch k test chosen otherwise, next)

and invoke h next index arguments =
  let pushed (code, next) given =
    let more, next = argument h next given in
    (code @ more @ [ Push Rax ], next)
  in
  let code, next = List.fold_left pushed ([], next) arguments in
  let popped = match arguments with [] -> [] | _ :: _ -> [ Add_imm (Rsp, imm (8 * List.length arguments)) ] in
  let saved = List.concat_map (fun x -> [ Movq_from_xmm (Rax, x); Push Rax ]) h.live in
  let restored = List.concat_map (fun x -> [ Pop Rcx; Movq_to_xmm (x, Rcx) ]) (List.rev h.live) in
  (saved @ code @ [ Call (Defined index) ] @ popped @ restored, next)

and arithmetic : type k. context -> int -> k Check.arithmetic -> instr list * int =
 fun h next -> function
  | Check.Operand o -> operand h next o
  | Check.Binary (operator, left, right) -> (
      match Check.arithmetic_scalar left with
      | Vocabulary.Integer_scalar integer ->
          let k = next in
          let left, next = arithmetic h (next + 1) left in
          let side = right_side h right in
          (match (side, immediate_binary Rax integer (operator : Vocabulary.integer_valued Vocabulary.operator)) with
          | Immediate n, Some applied -> (left @ applied n, next)
          | (Immediate _ | Into_rcx _ | Through_rax), (Some _ | None) ->
              let code, next = pair next left side (fun next -> arithmetic h next right) in
              (code @ binary k integer (operator : Vocabulary.integer_valued Vocabulary.operator), next))
      | Vocabulary.F64_scalar ->
          let code, next = f64_tree h next (Check.Binary (operator, left, right)) in
          (code @ [ Movq_from_xmm (Rax, h.target) ], next))

and f64_tree : context -> int -> Vocabulary.f64_valued Check.arithmetic -> instr list * int =
 fun h next a ->
  match a with
  | Check.Binary (operator, left, right) -> (
      let left_code, next = f64_tree h next left in
      match h.spare with
      | second :: rest ->
          let right_code, next = f64_tree { h with live = h.target :: h.live; target = second; spare = rest } next right in
          (left_code @ right_code @ [ f64_binary operator h.target second ], next)
      | [] ->
          let right_code, next = f64_tree h next right in
          ( left_code
            @ [ Movq_from_xmm (Rax, h.target); Push Rax ]
            @ right_code
            @ [ Pop Rax; Movq_to_xmm (Xmm0, Rax); f64_binary operator Xmm0 h.target; Movq_from_xmm (Rax, Xmm0); Movq_to_xmm (h.target, Rax) ],
            next ))
  | Check.Operand o -> (
      match shape o with
      | Indexed { held; index } ->
          let code, next = index_into_rcx h next index in
          ( code @ within Rcx held
            @ [ Load_f64_element { into = h.target; elements = elements_after_within h held; index = Rcx } ],
            next )
      | Leaf _ | Called _ | Converted_from _ | Chosen_from _ | Negated_from _ | Rooted _ ->
          let code, next = operand h next o in
          (code @ [ Movq_to_xmm (h.target, Rax) ], next))

and index_into_rcx h next index =
  match right_side h index with
  | Into_rcx code -> (code, next)
  | Immediate n -> ([ Mov_imm (Rcx, Imm32.to_int64 n) ], next)
  | Through_rax ->
      let code, next = arithmetic h next index in
      (code @ [ Mov (Rcx, Rax) ], next)

and immediate_binary reg integer operator =
  let overflow = Vocabulary.Overflow integer in
  match (integer, operator) with
  | Vocabulary.I64, Vocabulary.Add -> Some (fun n -> [ Add_imm (reg, n); Trap_if (Overflow, overflow) ])
  | Vocabulary.I64, Vocabulary.Subtract -> Some (fun n -> [ Sub_imm (reg, n); Trap_if (Overflow, overflow) ])
  | Vocabulary.I64, Vocabulary.Multiply -> Some (fun n -> [ Imul_imm (reg, n); Trap_if (Overflow, overflow) ])
  | Vocabulary.I64, (Vocabulary.Divide | Vocabulary.Remainder)
  | (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.U64), (Vocabulary.Add | Vocabulary.Subtract | Vocabulary.Multiply | Vocabulary.Divide | Vocabulary.Remainder) ->
      None

and compared next left side right =
  match side with
  | Immediate n -> (left @ [ Cmp_imm (Rax, n) ], next)
  | Into_rcx _ | Through_rax ->
      let code, next = pair next left side right in
      (code @ [ Cmp (Rax, Rcx) ], next)

and f64_binary operator a b =
  match operator with
  | Vocabulary.Add -> Addsd (a, b)
  | Vocabulary.Subtract -> Subsd (a, b)
  | Vocabulary.Multiply -> Mulsd (a, b)
  | Vocabulary.Divide -> Divsd (a, b)

and binary k integer operator =
  let overflow = Vocabulary.Overflow integer in
  let narrow =
    [ Mov_imm (Rdx, Vocabulary.value_bits (Vocabulary.largest integer)); Cmp (Rax, Rdx); Trap_if (Greater, overflow);
      Mov_imm (Rdx, Vocabulary.value_bits (Vocabulary.least integer)); Cmp (Rax, Rdx); Trap_if (Less, overflow) ]
  in
  let unsigned_narrow () = [ Cmp_imm (Rax, imm (Int64.to_int (Vocabulary.value_bits (Vocabulary.largest integer)))); Trap_if (Above, overflow) ] in
  let nonzero = [ Test (Rcx, Rcx); Trap_if (Equal, Vocabulary.Division_by_zero) ] in
  let signed_divide by_minus_one machine =
    nonzero
    @ [ Cmp_imm (Rcx, imm (-1)); Jump (Not_zero, Divides k) ]
    @ by_minus_one
    @ [ Jump (Always, Divided k); Here (Divides k); Cqo; Idiv Rcx ]
    @ machine
    @ [ Here (Divided k) ]
  in
  match (integer, operator) with
  | Vocabulary.I64, Vocabulary.Add -> [ Add (Rax, Rcx); Trap_if (Overflow, overflow) ]
  | Vocabulary.I64, Vocabulary.Subtract -> [ Sub (Rax, Rcx); Trap_if (Overflow, overflow) ]
  | Vocabulary.I64, Vocabulary.Multiply -> [ Imul (Rax, Rcx); Trap_if (Overflow, overflow) ]
  | Vocabulary.I64, Vocabulary.Divide -> signed_divide [ Neg Rax; Trap_if (Overflow, overflow) ] []
  | (Vocabulary.I64 | Vocabulary.I32), Vocabulary.Remainder -> signed_divide [ Zero Rax ] [ Mov (Rax, Rdx) ]
  | Vocabulary.I32, Vocabulary.Divide -> signed_divide [ Neg Rax ] [] @ narrow
  | Vocabulary.I32, Vocabulary.Add -> Add (Rax, Rcx) :: narrow
  | Vocabulary.I32, Vocabulary.Subtract -> Sub (Rax, Rcx) :: narrow
  | Vocabulary.I32, Vocabulary.Multiply -> Imul (Rax, Rcx) :: narrow
  | Vocabulary.U8, Vocabulary.Add -> Add (Rax, Rcx) :: unsigned_narrow ()
  | Vocabulary.U8, Vocabulary.Subtract -> Sub (Rax, Rcx) :: unsigned_narrow ()
  | Vocabulary.U8, Vocabulary.Multiply -> Imul (Rax, Rcx) :: unsigned_narrow ()
  | Vocabulary.U32, Vocabulary.Add -> [ Add32 (Rax, Rcx); Trap_if (Below, overflow) ]
  | Vocabulary.U32, Vocabulary.Subtract -> [ Sub32 (Rax, Rcx); Trap_if (Below, overflow) ]
  | Vocabulary.U32, Vocabulary.Multiply -> [ Mul32 Rcx; Trap_if (Overflow, overflow) ]
  | Vocabulary.U64, Vocabulary.Add -> [ Add (Rax, Rcx); Trap_if (Below, overflow) ]
  | Vocabulary.U64, Vocabulary.Subtract -> [ Sub (Rax, Rcx); Trap_if (Below, overflow) ]
  | Vocabulary.U64, Vocabulary.Multiply -> [ Mul Rcx; Trap_if (Overflow, overflow) ]
  | (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.U64), Vocabulary.Divide -> nonzero @ [ Zero Rdx; Div Rcx ]
  | (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.U64), Vocabulary.Remainder -> nonzero @ [ Zero Rdx; Div Rcx; Mov (Rax, Rdx) ]

and expr : type k. context -> int -> k Check.expr -> instr list * int =
 fun h next -> function
  | Check.Arithmetic s -> arithmetic h next s
  | Check.Choose { condition; chosen; otherwise } -> (
      let branching () =
        let k = next in
        let test, next = unless h (next + 1) condition (Otherwise k) in
        let chosen, next = expr h next chosen in
        let otherwise, next = expr h next otherwise in
        (branch k test chosen otherwise, next)
      in
      match (condition, Check.as_constant chosen, Check.as_constant otherwise) with
      | Check.Compare (relation, left, right), Some chosen_bits, Some otherwise_bits -> (
          match Check.arithmetic_scalar left with
          | Vocabulary.Integer_scalar integer -> moved h next integer relation left right chosen_bits otherwise_bits
          | Vocabulary.F64_scalar -> branching ())
      | Check.Compare _, None, (Some _ | None) | Check.Compare _, Some _, None -> branching ())

and moved :
    context ->
    int ->
    Vocabulary.integer ->
    Vocabulary.relation ->
    Vocabulary.integer_valued Check.arithmetic ->
    Vocabulary.integer_valued Check.arithmetic ->
    Int64.t ->
    Int64.t ->
    instr list * int =
 fun h next integer relation left right chosen otherwise ->
  let left, next = arithmetic h next left in
  let code, next = compared next left (right_side h right) (fun next -> arithmetic h next right) in
  (code @ [ Mov_imm (Rax, otherwise); Mov_imm (Rdx, chosen); Cmov (holding integer relation, Rax, Rdx) ], next)

and branch k test chosen otherwise =
  test @ chosen @ [ Jump (Always, Joined k); Here (Otherwise k) ] @ otherwise @ [ Here (Joined k) ]

and unless h next condition label =
  match condition with
  | Check.Compare (relation, left, right) -> (
      match Check.arithmetic_scalar left with
      | Vocabulary.Integer_scalar integer ->
          let left, next = arithmetic h next left in
          let code, next = compared next left (right_side h right) (fun next -> arithmetic h next right) in
          (code @ [ Jump (holding integer (negated relation), label) ], next)
      | Vocabulary.F64_scalar ->
          let j = next in
          let left, next = arithmetic h (next + 1) left in
          let code, next = pair next left (right_side h right) (fun next -> arithmetic h next right) in
          (code @ f64_jump relation (Held_true j) @ [ Jump (Always, label); Here (Held_true j) ], next))

and f64_jump relation label =
  let compared a b = [ Movq_to_xmm (Xmm0, Rax); Movq_to_xmm (Xmm1, Rcx); Ucomisd (a, b) ] in
  match relation with
  | Vocabulary.Greater -> compared Xmm0 Xmm1 @ [ Jump (Above, label) ]
  | Vocabulary.Greater_equal -> compared Xmm0 Xmm1 @ [ Jump (Above_or_equal, label) ]
  | Vocabulary.Less -> compared Xmm1 Xmm0 @ [ Jump (Above, label) ]
  | Vocabulary.Less_equal -> compared Xmm1 Xmm0 @ [ Jump (Above_or_equal, label) ]
  | Vocabulary.Equal -> compared Xmm0 Xmm1 @ [ Jump_equality (Ordered_equal, label) ]
  | Vocabulary.Not_equal -> compared Xmm0 Xmm1 @ [ Jump_equality (Unordered_or_unequal, label) ]

and negated = function
  | Vocabulary.Less -> Vocabulary.Greater_equal
  | Vocabulary.Less_equal -> Vocabulary.Greater
  | Vocabulary.Greater -> Vocabulary.Less_equal
  | Vocabulary.Greater_equal -> Vocabulary.Less
  | Vocabulary.Equal -> Vocabulary.Not_equal
  | Vocabulary.Not_equal -> Vocabulary.Equal

and holding integer relation =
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

let in_order lower next items =
  let pieces, next =
    List.fold_left
      (fun (pieces, next) item ->
        let more, next = lower next item in
        (more :: pieces, next))
      ([], next) items
  in
  (List.concat (List.rev pieces), next)

let printer : type k. k Vocabulary.scalar -> channel -> routine =
 fun scalar channel ->
  match scalar with
  | Vocabulary.Integer_scalar integer -> Digits (Vocabulary.signedness integer, channel)
  | Vocabulary.F64_scalar -> Print_f64 channel

let store h next local value =
  let code, next = expr h next value in
  (code @ [ Store (slot local, Rax) ], next)

let initialized h next (Check.Store { local; init }) = store h next local init

let exit_with code = [ Mov_imm (Rax, 60L); Mov_imm (Rdi, Int64.of_int code); Syscall ]
let stream_fd = function Stdout -> 1L | Stderr -> 2L
let stream_of = function Out _ -> Stdout | Diagnostic -> Stderr
let write_text stream text = [ Mov_imm (Rax, 1L); Mov_imm (Rdi, stream_fd stream); Lea_message (Rsi, text); Mov_imm (Rdx, Int64.of_int (String.length text)); Syscall ]

let rec step base returning h next = function
  | Check.If { condition; chosen; otherwise } ->
      let k = next in
      let test, next = unless h (next + 1) condition (Otherwise k) in
      let chosen, next = in_order (statement base returning h) next chosen in
      let otherwise, next = in_order (statement base returning h) next otherwise in
      (branch k test chosen otherwise, next)
  | Check.Loop found -> loop base returning h next found
  | Check.Run { func; arguments } -> invoke h next (Check.Func.index func) arguments
  | Check.Return r -> returning h next r
  | Check.Print { ending; value } ->
      let code, next = expr h next value in
      (code @ [ Call (Routine (printer (Check.expr_scalar value) (Out ending))) ], next)
  | Check.Draw_line { x1; y1; x2; y2 } ->
      let pushed = in_order (fun next value -> let code, next = expr h next value in (code @ [ Push Rax ], next)) in
      let code, next = pushed next [ x1; y1; x2; y2 ] in
      let shown offset ending = [ Load_stack (Rax, offset); Call (Routine (Print_f64 (Out ending))) ] in
      let between = write_text Stdout Vocabulary.line_between in
      ( code
        @ write_text Stdout Vocabulary.line_start
        @ shown 24 Vocabulary.Same_line
        @ between @ shown 16 Vocabulary.Same_line
        @ between @ shown 8 Vocabulary.Same_line
        @ between @ shown 0 Vocabulary.Newline
        @ [ Add_imm (Rsp, imm 32) ],
        next )
  | Check.Assign { local; value } -> store h next local value
  | Check.Assign_index { held; index; value } -> (
      match (Check.held_scalar held, value) with
      | Vocabulary.F64_scalar, Check.Arithmetic (Check.Binary _ as tree) ->
          let index, next = arithmetic h next index in
          let value, next = f64_tree h next tree in
          ( index @ [ Push Rax ] @ value @ [ Pop Rax ] @ within Rax held
            @ [ Store_f64_element { elements = elements_after_within h held; index = Rax; from = h.target } ],
            next )
      | (Vocabulary.F64_scalar | Vocabulary.Integer_scalar _), (Check.Arithmetic (Check.Operand _ | Check.Binary _) | Check.Choose _) ->
          let index, next = arithmetic h next index in
          let side = match value with Check.Arithmetic a -> right_side h a | Check.Choose _ -> Through_rax in
          let code, next = pair next index side (fun next -> expr h next value) in
          ( code @ within Rax held
            @ [ Store_element { elements = elements_after_within h held; index = Rax; from = Rcx; width = held_width held } ],
            next ))
  | Check.Assign_proved { proof; value } ->
      let held = Check.Proof.held proof in
      let value, next = expr h next value in
      let header, source = elements h held in
      ( value
        @ [ Mov (Rcx, Rax); Load (Rax, slot (Check.Proof.counter proof)) ]
        @ header
        @ [ Store_element { elements = source; index = Rax; from = Rcx; width = held_width held } ],
        next )
  | Check.Push { held; value } ->
      let code, next = expr h next value in
      (code @ [ reference Rdx held; Call (Routine (Array_push (held_width held))) ], next)
  | Check.Expect { at; relation; actual; expected } ->
      let scalar = Check.arithmetic_scalar actual in
      let k = next in
      let actual, next = arithmetic h (next + 1) actual in
      let code, next = pair next actual (right_side h expected) (fun next -> arithmetic h next expected) in
      let shown offset = [ Load_stack (Rax, offset); Call (Routine (printer scalar Diagnostic)) ] in
      let piece = function Vocabulary.Text text -> write_text Stderr text | Vocabulary.Got -> shown 0 | Vocabulary.Expected -> shown 8 in
      let passed =
        match scalar with
        | Vocabulary.Integer_scalar integer -> [ Cmp (Rax, Rcx); Jump (holding integer relation, Passed k) ]
        | Vocabulary.F64_scalar -> f64_jump relation (Passed k)
      in
      ( code
        @ passed
        @ [ Push Rcx; Push Rax ]
        @ List.concat_map piece (Vocabulary.expect_message at relation)
        @ exit_with Vocabulary.failure_status
        @ [ Here (Passed k) ],
        next )

and looped base returning h next = function
  | Check.Bind_each found -> initialized h next found
  | Check.Each s -> step base returning h next s

and loop base returning enclosing next = function
  | Check.While { condition; body } ->
      let k = next in
      let test, next = unless enclosing (next + 1) condition (Loop_exit k) in
      let body, next = in_order (looped base returning enclosing) next body in
      ( [ Here (Loop_region k); Here (Loop_top k) ]
        @ test
        @ body
        @ [ Jump (Always, Loop_top k); Here (Loop_exit k) ],
        next )
  | Check.Range { counter; limit; lo; hi; body; lengths; guard } ->
      let k = next in
      let { Check.set_counter; set_limit; condition; body = _ } = Check.range_loop ~counter ~limit ~lo ~hi body in
      let from, next = initialized enclosing (next + 1) set_counter in
      let upto, next = initialized enclosing next set_limit in
      let hoisting, h =
        match lengths with
        | Check.Lengths_of_its_body Check.Some_length_may_change -> ([], fresh [])
        | Check.Lengths_of_its_body (Check.Every_length_fixed indexed) ->
            let hoisting = List.mapi (fun j held -> (held, Slot (base + j))) indexed in
            (hoisting, fresh hoisting)
        | Check.Lengths_fixed_outside -> ([], enclosing)
      in
      let loop_code k body next =
        let test, next = unless h next condition (Loop_exit k) in
        let body, next = in_order (looped base returning h) next body in
        ( [ Here (Loop_top k) ] @ test
          @ body
          @ [ Load (Rax, slot counter); Inc Rax; Store (slot counter, Rax); Jump (Always, Loop_top k); Here (Loop_exit k) ],
          next )
      in
      let setup =
        [ Here (Loop_region k) ] @ from @ upto
        @ List.concat_map
            (fun (found, s) ->
              match found with Check.Some_held held -> [ reference Rdx held; Load_memory (Rdx, Elements_at Rdx); Store (s, Rdx) ])
            hoisting
      in
      (match guard with
      | Check.Unguarded ->
          let code, next = loop_code k body next in
          (setup @ code, next)
      | Check.Guarded_by guard ->
          let j = next in
          let holds, fast_body = Check.guarded_loop ~limit guard body in
          let test, next = unless h (next + 1) holds (Otherwise j) in
          let fast, next = loop_code k fast_body next in
          let slow_k = next in
          let slow, next = loop_code slow_k body (next + 1) in
          ( setup @ test @ fast @ [ Jump (Always, Joined j); Here (Otherwise j); Here (Loop_region k) ] @ slow @ [ Here (Joined j) ],
            next ))

and statement base returning h next = function
  | Check.Bind found -> initialized h next found
  | Check.Step s -> step base returning h next s

let never _ _ n = Vocabulary.never n

let top base next = function
  | Check.Set_global { global; init } ->
      let code, next = expr (fresh []) next init in
      (code @ [ Store_global (Global (Check.Global.index global), Rax) ], next)
  | Check.Set_array_global { global; elements = items } ->
      let k = Check.Array_global.index global in
      let w = held_width (Check.Global_held global) in
      let length = List.length items in
      let stored, next =
        in_order
          (fun next (j, item) ->
            let code, next = expr (fresh []) next item in
            ( code
              @ [ Mov_imm (Rcx, Int64.of_int j); Lea_array (Rdx, k);
                  Store_element { elements = Behind_header { header = Rdx; pointer = Rdx }; index = Rcx; from = Rax; width = w } ],
              next ))
          next
          (List.mapi (fun j item -> (j, item)) items)
      in
      ( [ Lea_array (Rdx, k); Mov_imm (Rax, Int64.of_int length); Store_memory (Length_at Rdx, Rax);
          Mov_imm (Rax, Int64.of_int (reserved length)); Store_memory (Capacity_at Rdx, Rax); Mov (Rax, Rdx); Add_imm (Rax, imm header_bytes); Store_memory (Elements_at Rdx, Rax) ]
        @ stored,
        next )
  | Check.Statement s -> statement base never (fresh []) next s

let left _ next () = ([ Jump (Always, Epilogue) ], next)

let returned h next value =
  let code, next = expr h next value in
  (code @ [ Jump (Always, Epilogue) ], next)

let digits (signedness, channel) =
  let start =
    match channel with
    | Out Vocabulary.Newline -> [ Dec Rsi; Mov_imm (Rdx, 10L); Store_dl_at_rsi ]
    | Out Vocabulary.Same_line | Diagnostic -> []
  in
  let digit_loop =
    match signedness with
    | Vocabulary.Signed ->
        [ Here Digit_loop; Cqo; Idiv Rcx; Test (Rdx, Rdx); Jump (Not_negative, Digit_positive); Neg Rdx;
          Here Digit_positive; Add_imm (Rdx, imm 48); Dec Rsi; Store_dl_at_rsi;
          Test (Rax, Rax); Jump (Not_zero, Digit_loop);
          Test (Rdi, Rdi); Jump (Not_negative, Positive);
          Dec Rsi; Mov_imm (Rdx, 45L); Store_dl_at_rsi; Here Positive ]
    | Vocabulary.Unsigned ->
        [ Here Digit_loop; Zero Rdx; Div Rcx; Add_imm (Rdx, imm 48); Dec Rsi; Store_dl_at_rsi;
          Test (Rax, Rax); Jump (Not_zero, Digit_loop) ]
  in
  [ Sub_imm (Rsp, imm buffer_bytes); Lea_stack (Rsi, buffer_bytes) ]
  @ start
  @ (match signedness with Vocabulary.Signed -> [ Mov (Rdi, Rax) ] | Vocabulary.Unsigned -> [])
  @ [ Mov_imm (Rcx, 10L) ]
  @ digit_loop
  @ [ Lea_stack (Rdx, buffer_bytes); Sub (Rdx, Rsi);
      Mov_imm (Rax, 1L); Mov_imm (Rdi, stream_fd (stream_of channel)); Syscall; Add_imm (Rsp, imm buffer_bytes); Ret ]


let outputs =
  Vocabulary.listed (function Out Vocabulary.Newline -> Some (Out Vocabulary.Same_line) | Out Vocabulary.Same_line -> Some Diagnostic | Diagnostic -> None) (Out Vocabulary.Newline)

let channels = List.concat_map (fun channel -> List.map (fun signedness -> (signedness, channel)) Vocabulary.signednesses) outputs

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
  let here label = Here (Printed label) in
  let put c = [ Mov_imm (Rdx, Int64.of_int (Char.code c)); Store_byte (Rsi, 0, Rdx); Inc Rsi ] in
  let put_text s = List.concat_map put (List.init (String.length s) (String.get s)) in
  [ Sub_imm (Rsp, imm frame); Mov (Rdi, Rax) ]
  @ [ Mov_imm (Rcx, 0x7FF0000000000000L); Mov (Rdx, Rdi); And (Rdx, Rcx); Cmp (Rdx, Rcx); go Not_zero Finite ]
  @ [ Mov_imm (Rcx, fraction_mask); Test (Rdi, Rcx); go Not_zero Not_a_number ]
  @ [ Test (Rdi, Rdi); go Not_negative Infinite ] @ put '-' @ [ here Infinite ] @ put_text "inf" @ [ go Always Finished ]
  @ [ here Not_a_number ] @ put_text "nan" @ [ go Always Finished ]
  @ [ here Finite; Test (Rdi, Rdi); go Not_negative Positive_value ] @ put '-' @ [ here Positive_value ]
  @ [ Mov_imm (Rcx, Int64.max_int); And (Rdi, Rcx); Test (Rdi, Rdi); go Not_zero Nonzero ]
  @ put_text "0.0000000000000000e+00" @ [ go Always Finished ]
  @ [ here Nonzero; Mov (Rax, Rdi); Shr_imm (Rax, 52); Mov_imm (Rcx, fraction_mask); And (Rdi, Rcx);
      Test (Rax, Rax); go Not_zero Normal; Mov_imm (Rax, -1074L); go Always Scaled;
      here Normal; Mov_imm (Rcx, 0x10000000000000L); Or (Rdi, Rcx); Sub_imm (Rax, imm 1075);
      here Scaled; Test (Rax, Rax); go Not_negative Doubling;
      Neg Rax; Store_stack (count, Rax); Store_stack (shift, Rax); Mov_imm (Rcx, 5L); Store_stack (factor, Rcx); go Always Factor_chosen;
      here Doubling; Store_stack (count, Rax); Zero Rcx; Store_stack (shift, Rcx); Mov_imm (Rcx, 2L); Store_stack (factor, Rcx);
      here Factor_chosen; Store_stack (text, Rsi);
      Mov (Rax, Rdi); Zero Rdx; Mov_imm (Rcx, billion); Div Rcx; Zero Rdi; Store_limb (Rdi, Rdx); Inc Rdi; Store_limb (Rdi, Rax);
      Mov_imm (Rax, 2L); Store_stack (n, Rax);
      here Scale_loop; Load_stack (Rax, count); Test (Rax, Rax); go Equal Scale_done; Dec Rax; Store_stack (count, Rax);
      Zero Rdi; Zero Rsi;
      here Limb_loop; Load_stack (Rax, n); Cmp (Rdi, Rax); go Above_or_equal Limb_done;
      Load_limb (Rax, Rdi); Load_stack (Rcx, factor); Mul Rcx; Add (Rax, Rsi); Zero Rdx; Mov_imm (Rcx, billion); Div Rcx;
      Store_limb (Rdi, Rdx); Mov (Rsi, Rax); Inc Rdi; go Always Limb_loop;
      here Limb_done; Test (Rsi, Rsi); go Equal Scale_loop; Store_limb (Rdi, Rsi); Inc Rdi; Store_stack (n, Rdi); go Always Scale_loop;
      here Scale_done; Lea_stack (Rsi, digits_at); Mov_imm (Rax, 48L); Store_byte (Rsi, 0, Rax); Inc Rsi; Load_stack (Rdi, n);
      here Digit_limb; Test (Rdi, Rdi); go Equal Digits_done; Dec Rdi; Load_limb (Rax, Rdi); Store_stack (chunk, Rsi); Add_imm (Rsi, imm 9);
      here Digit_byte; Dec Rsi; Zero Rdx; Mov_imm (Rcx, 10L); Div Rcx; Add_imm (Rdx, imm 48); Store_byte (Rsi, 0, Rdx);
      Load_stack (Rcx, chunk); Cmp (Rsi, Rcx); go Not_zero Digit_byte; Add_imm (Rsi, imm 9); go Always Digit_limb;
      here Digits_done; Store_stack (stop, Rsi); Mov_imm (Rcx, 20L); Mov_imm (Rax, 48L);
      here Padding; Store_byte (Rsi, 0, Rax); Inc Rsi; Dec Rcx; go Not_zero Padding;
      Lea_stack (Rsi, digits_at + 1);
      here Leading; Load_byte (Rax, Rsi, 0); Cmp_imm (Rax, imm 48); go Not_zero Led; Inc Rsi; go Always Leading;
      here Led; Load_byte (Rax, Rsi, 17); Cmp_imm (Rax, imm 53); go Below Rounded; go Above Round_up;
      Load_byte (Rdi, Rsi, 16); And_imm (Rdi, imm 1); Mov (Rcx, Rsi); Add_imm (Rcx, imm 18); Load_stack (Rdx, stop);
      here Sticky; Cmp (Rcx, Rdx); go Above_or_equal Sticky_done; Load_byte (Rax, Rcx, 0); Cmp_imm (Rax, imm 48); go Not_zero Round_up;
      Inc Rcx; go Always Sticky;
      here Sticky_done; Test (Rdi, Rdi); go Equal Rounded;
      here Round_up; Mov (Rcx, Rsi); Add_imm (Rcx, imm 16);
      here Carry; Load_byte (Rax, Rcx, 0); Cmp_imm (Rax, imm 57); go Not_zero Carried; Mov_imm (Rax, 48L); Store_byte (Rcx, 0, Rax);
      Dec Rcx; go Always Carry;
      here Carried; Inc Rax; Store_byte (Rcx, 0, Rax); Cmp (Rcx, Rsi); go Above_or_equal Rounded; Mov (Rsi, Rcx);
      here Rounded; Load_stack (Rax, stop); Sub (Rax, Rsi); Dec Rax; Load_stack (Rcx, shift); Sub (Rax, Rcx);
      Store_stack (exponent, Rax); Mov (Rdi, Rsi); Load_stack (Rsi, text);
      Load_byte (Rax, Rdi, 0); Store_byte (Rsi, 0, Rax); Inc Rsi ]
  @ put '.'
  @ [ Inc Rdi; Mov_imm (Rcx, 16L);
      here Copying; Load_byte (Rax, Rdi, 0); Store_byte (Rsi, 0, Rax); Inc Rsi; Inc Rdi; Dec Rcx; go Not_zero Copying ]
  @ put 'e'
  @ [ Load_stack (Rax, exponent); Test (Rax, Rax); go Not_negative Exponent_positive; Neg Rax ]
  @ put '-'
  @ [ go Always Exponent_signed; here Exponent_positive ]
  @ put '+'
  @ [ here Exponent_signed; Cmp_imm (Rax, imm 100); go Below Small_exponent;
      Zero Rdx; Mov_imm (Rcx, 100L); Div Rcx; Add_imm (Rax, imm 48); Store_byte (Rsi, 0, Rax); Inc Rsi; Mov (Rax, Rdx);
      here Small_exponent; Zero Rdx; Mov_imm (Rcx, 10L); Div Rcx; Add_imm (Rax, imm 48); Store_byte (Rsi, 0, Rax); Inc Rsi;
      Add_imm (Rdx, imm 48); Store_byte (Rsi, 0, Rdx); Inc Rsi;
      here Finished; Add_imm (Rsp, imm frame); Ret ]

let print_f64 channel =
  let ending =
    match channel with
    | Out Vocabulary.Newline -> [ Mov_imm (Rdx, 10L); Store_byte (Rsi, 0, Rdx); Inc Rsi ]
    | Out Vocabulary.Same_line | Diagnostic -> []
  in
  [ Sub_imm (Rsp, imm text_bytes_of_any_f64); Lea_stack (Rsi, 0); Call (Routine F64_text) ]
  @ ending
  @ [ Mov (Rdx, Rsi); Lea_stack (Rsi, 0); Sub (Rdx, Rsi); Mov_imm (Rax, 1L); Mov_imm (Rdi, stream_fd (stream_of channel)); Syscall;
      Add_imm (Rsp, imm text_bytes_of_any_f64); Ret ]

let push_routine w =
  [ Push Rax; Load_memory (Rax, Length_at Rdx); Cmp_memory (Rax, Capacity_at Rdx); Jump (Below, Push_room);
    Mov_imm (Rax, brk); Zero Rdi; Syscall; Mov (Rsi, Rax);
    Load_memory (Rdi, Capacity_at Rdx); Mov_imm (Rcx, Int64.of_int (2 * width_bytes w)); Imul (Rdi, Rcx); Add_imm (Rdi, imm 7); And_imm (Rdi, imm (-8)); Add (Rdi, Rsi);
    Mov_imm (Rax, brk); Syscall; Cmp (Rax, Rdi); Trap_if (Below, Vocabulary.Out_of_memory);
    Copy_elements { header = Rdx; block = Rsi; pointer = Rdi; counter = Rcx; value = Rax; width = w };
    Store_memory (Elements_at Rdx, Rsi); Load_memory (Rax, Capacity_at Rdx); Add (Rax, Rax); Store_memory (Capacity_at Rdx, Rax);
    Here Push_room; Load_memory (Rcx, Length_at Rdx); Pop Rax;
    Store_element { elements = Behind_header { header = Rdx; pointer = Rdi }; index = Rcx; from = Rax; width = w }; Inc Rcx; Store_memory (Length_at Rdx, Rcx); Ret ]

let trap_routine trap = write_text Stderr (Vocabulary.trap_text trap) @ exit_with (Vocabulary.trap_status trap)

let pool = [ R8; R9; R10; R12; R13; R14; R15 ]

let rec encloses outer inner =
  outer = inner || match inner with Within (_, around) -> encloses outer around | Function_wide -> false

let conflicts a b = encloses a b || encloses b a

let rec common a b = if encloses a b then a else match a with Within (_, around) -> common around b | Function_wide -> Function_wide

let homes code =
  let touched (span, heat, entered, found) i =
    match i with
    | Here (Loop_region k) -> (Within (k, span), heat, (span, heat) :: entered, found)
    | Here (Loop_top _) -> (span, 16 * (match entered with (_, outside) :: _ -> outside | [] -> 1), entered, found)
    | Here (Loop_exit _) -> (
        match entered with (around, outside) :: rest -> (around, outside, rest, found) | [] -> (Function_wide, 1, [], found))
    | Here
        ( Digit_loop | Digit_positive | Positive | Push_room | Otherwise _ | Joined _ | Divides _ | Divided _ | Passed _ | Held_true _
        | Unhalved _ | Converted _ | Printed _ | Epilogue ) ->
        (span, heat, entered, found)
    | Load (_, s) | Store (s, _) | Load_element { elements = Hoisted { slot = s; pointer = _ }; _ } | Store_element { elements = Hoisted { slot = s; pointer = _ }; _ } | Load_f64_element { elements = Hoisted { slot = s; pointer = _ }; _ } | Store_f64_element { elements = Hoisted { slot = s; pointer = _ }; _ } ->
        (span, heat, entered, (s, span, heat) :: found)
    | Mov_imm _ | Mov _ | Load_argument _ | Store_global _ | Load_global _ | Lea_array _ | Load_memory _ | Store_memory _
  | Cmp_memory _ | Load_element { elements = Hoisted_home _ | Behind_header _; _ }
  | Store_element { elements = Hoisted_home _ | Behind_header _; _ } | Load_f64_element { elements = Hoisted_home _ | Behind_header _; _ } | Store_f64_element { elements = Hoisted_home _ | Behind_header _; _ } | Copy_elements _ | Add _ | Sub _ | Imul _ | Imul_imm _ | Cmov _ | Add32 _ | Sub32 _ | Mul32 _
  | Add_imm _ | Sub_imm _ | And_imm _ | Cmp _ | Cmp_imm _ | Test _ | Zero _ | Inc _ | Dec _ | Neg _ | Cqo | Idiv _ | Mul _
  | Div _ | Push _ | Pop _ | Store_dl_at_rsi | Lea_stack _ | Load_stack _ | Lea_message _ | Jump _ | Trap_if _ | Call _ | Ret
  | Syscall | Jump_equality _ | Movq_to_xmm _ | Movq_from_xmm _ | Addsd _ | Subsd _ | Mulsd _ | Divsd _ | Sqrtsd _
  | Ucomisd _ | Cvtsi2sd _ | Roundsd _ | Cvttsd2si _ | Shr_imm _ | Or _ | Xor _ | And _ | Store_stack _ | Load_limb _ | Store_limb _ | Load_byte _ | Store_byte _ ->
        (span, heat, entered, found)
  in
  let _, _, _, found = List.fold_left touched (Function_wide, 1, [], []) code in
  let weighed s =
    let mine = List.filter (fun (t, _, _) -> t = s) found in
    let weight = List.fold_left (fun total (_, _, heat) -> total + heat) 0 mine in
    let region =
      match List.map (fun (_, span, _) -> span) mine with
      | [] -> Function_wide
      | first :: rest -> List.fold_left common first rest
    in
    (s, weight, region)
  in
  let ranked =
    List.sort
      (fun (Slot a, wa, _) (Slot b, wb, _) -> if wa <> wb then compare wb wa else compare a b)
      (List.map weighed (List.sort_uniq compare (List.map (fun (s, _, _) -> s) found)))
  in
  List.fold_left
    (fun held (s, _, region) ->
      let taken = List.filter_map (fun (_, r, home) -> if conflicts region r then Some home else None) held in
      match List.find_opt (fun home -> not (List.mem home taken)) pool with
      | Some home -> (s, region, home) :: held
      | None -> held)
    [] ranked
  |> List.map (fun (s, _, home) -> (s, home))

let homed held i =
  match i with
  | Load (reg, s) -> ( match List.assoc_opt s held with Some home -> Mov (reg, home) | None -> i)
  | Store (s, reg) -> ( match List.assoc_opt s held with Some home -> Mov (home, reg) | None -> i)
  | Load_element ({ elements = Hoisted { slot = s; pointer = _ }; _ } as l) -> (
      match List.assoc_opt s held with Some home -> Load_element { l with elements = Hoisted_home home } | None -> i)
  | Store_element ({ elements = Hoisted { slot = s; pointer = _ }; _ } as l) -> (
      match List.assoc_opt s held with Some home -> Store_element { l with elements = Hoisted_home home } | None -> i)
  | Load_f64_element ({ elements = Hoisted { slot = s; pointer = _ }; _ } as l) -> (
      match List.assoc_opt s held with Some home -> Load_f64_element { l with elements = Hoisted_home home } | None -> i)
  | Store_f64_element ({ elements = Hoisted { slot = s; pointer = _ }; _ } as l) -> (
      match List.assoc_opt s held with Some home -> Store_f64_element { l with elements = Hoisted_home home } | None -> i)
  | Here _ | Mov_imm _ | Mov _ | Load_argument _ | Store_global _ | Load_global _ | Lea_array _ | Load_memory _ | Store_memory _
  | Cmp_memory _ | Load_element { elements = Hoisted_home _ | Behind_header _; _ }
  | Store_element { elements = Hoisted_home _ | Behind_header _; _ } | Load_f64_element { elements = Hoisted_home _ | Behind_header _; _ } | Store_f64_element { elements = Hoisted_home _ | Behind_header _; _ } | Copy_elements _ | Add _ | Sub _ | Imul _ | Imul_imm _ | Cmov _ | Add32 _ | Sub32 _ | Mul32 _
  | Add_imm _ | Sub_imm _ | And_imm _ | Cmp _ | Cmp_imm _ | Test _ | Zero _ | Inc _ | Dec _ | Neg _ | Cqo | Idiv _ | Mul _
  | Div _ | Push _ | Pop _ | Store_dl_at_rsi | Lea_stack _ | Load_stack _ | Lea_message _ | Jump _ | Trap_if _ | Call _ | Ret
  | Syscall | Jump_equality _ | Movq_to_xmm _ | Movq_from_xmm _ | Addsd _ | Subsd _ | Mulsd _ | Divsd _ | Sqrtsd _
  | Ucomisd _ | Cvtsi2sd _ | Roundsd _ | Cvttsd2si _ | Shr_imm _ | Or _ | Xor _ | And _ | Store_stack _ | Load_limb _ | Store_limb _ | Load_byte _ | Store_byte _ ->
      i

let number = function
  | Rax -> 0
  | Rcx -> 1
  | Rdx -> 2
  | Rbx -> 3
  | Rsp -> 4
  | Rbp -> 5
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

let here = function
  | Here label -> Some label
  | Mov_imm _ | Mov _ | Load _ | Load_argument _ | Store _ | Add _ | Sub _ | Imul _ | Imul_imm _ | Cmov _ | Add32 _ | Sub32 _ | Mul32 _ | Add_imm _ | Sub_imm _ | And_imm _ | Cmp _
  | Cmp_imm _ | Test _ | Zero _ | Inc _ | Dec _ | Neg _ | Cqo | Idiv _ | Mul _ | Div _ | Push _ | Pop _
  | Store_dl_at_rsi | Lea_stack _ | Load_stack _ | Lea_message _ | Load_global _ | Store_global _ | Lea_array _ | Load_memory _
  | Store_memory _ | Cmp_memory _ | Load_element _ | Store_element _ | Load_f64_element _ | Store_f64_element _ | Copy_elements _ | Jump _ | Trap_if _ | Call _ | Ret
  | Syscall | Jump_equality _ | Movq_to_xmm _ | Movq_from_xmm _ | Addsd _ | Subsd _ | Mulsd _ | Divsd _ | Sqrtsd _
  | Ucomisd _ | Cvtsi2sd _ | Roundsd _ | Cvttsd2si _ | Shr_imm _ | Or _ | Xor _ | And _ | Store_stack _ | Load_limb _ | Store_limb _ | Load_byte _ | Store_byte _ ->
      None

let memory_base = function Length_at base | Capacity_at base | Elements_at base -> base

let elements_source = function Hoisted _ -> [] | Hoisted_home home -> [ home ] | Behind_header { header; pointer = _ } -> [ header ]

let pointer_written = function Hoisted_home _ -> [] | Hoisted { slot = _; pointer } | Behind_header { header = _; pointer } -> [ pointer ]

type registers_touched = { reads : reg list; writes : reg list }

let scratch = [ Rax; Rcx; Rdx ]
let routine_registers = [ Rax; Rcx; Rdx; Rsi; Rdi; R11 ]

let touched_by = function
  | Mov_imm (r, _) | Load (r, _) | Load_argument (r, _) | Load_global (r, _) | Lea_array (r, _) | Zero r | Pop r | Lea_stack (r, _)
  | Load_stack (r, _) | Lea_message (r, _) | Movq_from_xmm (r, _) | Cvttsd2si (r, _) ->
      { reads = []; writes = [ r ] }
  | Mov (d, s) -> { reads = [ s ]; writes = [ d ] }
  | Store (_, r) | Store_global (_, r) | Push r | Store_stack (_, r) | Movq_to_xmm (_, r) | Cvtsi2sd (_, r) | Cmp_imm (r, _) -> { reads = [ r ]; writes = [] }
  | Load_memory (r, m) -> { reads = [ memory_base m ]; writes = [ r ] }
  | Store_memory (m, r) | Cmp_memory (r, m) -> { reads = [ memory_base m; r ]; writes = [] }
  | Load_element { into; elements; index; load = _ } -> { reads = index :: elements_source elements; writes = into :: pointer_written elements }
  | Store_element { elements; index; from; width = _ } -> { reads = index :: from :: elements_source elements; writes = pointer_written elements }
  | Load_f64_element { into = _; elements; index } | Store_f64_element { elements; index; from = _ } ->
      { reads = index :: elements_source elements; writes = pointer_written elements }
  | Copy_elements { header; block; pointer; counter; value; width = _ } -> { reads = [ header; block ]; writes = [ pointer; counter; value ] }
  | Add (d, s) | Sub (d, s) | Imul (d, s) | Or (d, s) | Xor (d, s) | And (d, s) | Add32 (d, s) | Sub32 (d, s) | Cmov (_, d, s) ->
      { reads = [ d; s ]; writes = [ d ] }
  | Mul32 r | Mul r -> { reads = [ Rax; r ]; writes = [ Rax; Rdx ] }
  | Idiv r | Div r -> { reads = [ Rax; Rdx; r ]; writes = [ Rax; Rdx ] }
  | Imul_imm (r, _) | Add_imm (r, _) | Sub_imm (r, _) | And_imm (r, _) | Inc r | Dec r | Neg r | Shr_imm (r, _) -> { reads = [ r ]; writes = [ r ] }
  | Cmp (x, y) | Test (x, y) -> { reads = [ x; y ]; writes = [] }
  | Cqo -> { reads = [ Rax ]; writes = [ Rdx ] }
  | Store_dl_at_rsi -> { reads = [ Rdx; Rsi ]; writes = [] }
  | Load_limb (r, i) -> { reads = [ i ]; writes = [ r ] }
  | Store_limb (i, r) -> { reads = [ i; r ]; writes = [] }
  | Load_byte (r, base, _) -> { reads = [ base ]; writes = [ r ] }
  | Store_byte (base, _, r) -> { reads = [ base; r ]; writes = [] }
  | Trap_if _ | Addsd _ | Subsd _ | Mulsd _ | Divsd _ | Sqrtsd _ | Ucomisd _ | Roundsd _ | Here _ | Jump _ | Jump_equality _ -> { reads = []; writes = [] }
  | Call (Defined _) -> { reads = []; writes = routine_registers }
  | Call (Routine _) -> { reads = routine_registers; writes = routine_registers }
  | Syscall -> { reads = [ Rax; Rdi; Rsi; Rdx ]; writes = [ Rax; Rcx; R11 ] }
  | Ret -> { reads = [ Rax ]; writes = [] }

type flow = Falls_through | Jumps_to of label | Branches_to of label | Ends

let flow_of = function
  | Jump (Always, l) -> Jumps_to l
  | Jump ((Overflow | Not_zero | Not_negative | Greater_or_equal | Equal | Greater | Less_or_equal | Above | Below_or_equal | Below | Above_or_equal | Less | Parity), l) -> Branches_to l
  | Jump_equality ((Ordered_equal | Unordered_or_unequal), l) -> Branches_to l
  | Ret -> Ends
  | Mov_imm _ | Mov _ | Load _ | Load_argument _ | Store _ | Load_global _ | Store_global _ | Lea_array _ | Load_memory _ | Store_memory _
  | Cmp_memory _ | Load_element _ | Store_element _ | Load_f64_element _ | Store_f64_element _ | Copy_elements _ | Add _ | Sub _ | Imul _
  | Imul_imm _ | Cmov _ | Add32 _ | Sub32 _ | Mul32 _ | Add_imm _ | Sub_imm _ | And_imm _ | Cmp _ | Cmp_imm _ | Test _ | Zero _ | Inc _ | Dec _
  | Neg _ | Cqo | Idiv _ | Mul _ | Div _ | Push _ | Pop _ | Store_dl_at_rsi | Lea_stack _ | Load_stack _ | Lea_message _ | Trap_if _
  | Movq_to_xmm _ | Movq_from_xmm _ | Addsd _ | Subsd _ | Mulsd _ | Divsd _ | Sqrtsd _ | Ucomisd _ | Cvtsi2sd _ | Roundsd _ | Cvttsd2si _
  | Shr_imm _ | Or _ | Xor _ | And _ | Store_stack _ | Load_limb _ | Store_limb _ | Load_byte _ | Store_byte _ | Here _ | Call _ | Syscall ->
      Falls_through

let bit reg = 1 lsl number reg
let mask regs = List.fold_left (fun m r -> m lor bit r) 0 regs
let every_register = (1 lsl 16) - 1

let registers_live_after_each_instruction instrs =
  let n = Array.length instrs in
  let labels = Hashtbl.create 16 in
  Array.iteri (fun k i -> Option.iter (fun l -> Hashtbl.replace labels l k) (here i)) instrs;
  let live_in = Array.make n 0 and live_out = Array.make n 0 in
  let at l = match Hashtbl.find_opt labels l with Some k -> live_in.(k) | None -> every_register in
  let rec settle () =
    let changed = ref false in
    for k = n - 1 downto 0 do
      let next = if k + 1 < n then live_in.(k + 1) else every_register in
      let out = match flow_of instrs.(k) with Falls_through -> next | Jumps_to l -> at l | Branches_to l -> next lor at l | Ends -> 0 in
      let { reads; writes } = touched_by instrs.(k) in
      let into = mask reads lor (out land lnot (mask writes)) in
      if out <> live_out.(k) || into <> live_in.(k) then (
        live_out.(k) <- out;
        live_in.(k) <- into;
        changed := true)
    done;
    if !changed then settle ()
  in
  settle ();
  live_out

let renamed_source scratch_reg home = function
  | Behind_header { header; pointer } when header = scratch_reg -> Behind_header { header = home; pointer }
  | (Hoisted _ | Hoisted_home _ | Behind_header _) as e -> e

let read_through scratch_reg home i =
  let swap r = if r = scratch_reg then home else r in
  match i with
  | Mov (d, s) -> Mov (d, swap s)
  | Store (s, r) -> Store (s, swap r)
  | Store_global (g, r) -> Store_global (g, swap r)
  | Push r -> Push (swap r)
  | Store_stack (disp, r) -> Store_stack (disp, swap r)
  | Movq_to_xmm (x, r) -> Movq_to_xmm (x, swap r)
  | Cvtsi2sd (x, r) -> Cvtsi2sd (x, swap r)
  | Cmp_imm (r, n) -> Cmp_imm (swap r, n)
  | Load_memory (r, Length_at b) -> Load_memory (r, Length_at (swap b))
  | Load_memory (r, Capacity_at b) -> Load_memory (r, Capacity_at (swap b))
  | Load_memory (r, Elements_at b) -> Load_memory (r, Elements_at (swap b))
  | Store_memory (Length_at b, r) -> Store_memory (Length_at (swap b), swap r)
  | Store_memory (Capacity_at b, r) -> Store_memory (Capacity_at (swap b), swap r)
  | Store_memory (Elements_at b, r) -> Store_memory (Elements_at (swap b), swap r)
  | Cmp_memory (r, Length_at b) -> Cmp_memory (swap r, Length_at (swap b))
  | Cmp_memory (r, Capacity_at b) -> Cmp_memory (swap r, Capacity_at (swap b))
  | Cmp_memory (r, Elements_at b) -> Cmp_memory (swap r, Elements_at (swap b))
  | Load_element l -> Load_element { l with index = swap l.index; elements = renamed_source scratch_reg home l.elements }
  | Store_element l -> Store_element { l with index = swap l.index; from = swap l.from; elements = renamed_source scratch_reg home l.elements }
  | Load_f64_element l -> Load_f64_element { l with index = swap l.index; elements = renamed_source scratch_reg home l.elements }
  | Store_f64_element l -> Store_f64_element { l with index = swap l.index; elements = renamed_source scratch_reg home l.elements }
  | Cmp (x, y) -> Cmp (swap x, swap y)
  | Test (x, y) -> Test (swap x, swap y)
  | Store_limb (ix, r) -> Store_limb (swap ix, swap r)
  | Load_limb (r, ix) -> Load_limb (r, swap ix)
  | Load_byte (r, base, disp) -> Load_byte (r, swap base, disp)
  | Store_byte (base, disp, r) -> Store_byte (swap base, disp, swap r)
  | Add (d, s) -> Add (d, swap s)
  | Sub (d, s) -> Sub (d, swap s)
  | Imul (d, s) -> Imul (d, swap s)
  | Or (d, s) -> Or (d, swap s)
  | Xor (d, s) -> Xor (d, swap s)
  | And (d, s) -> And (d, swap s)
  | Add32 (d, s) -> Add32 (d, swap s)
  | Sub32 (d, s) -> Sub32 (d, swap s)
  | Cmov (c, d, s) -> Cmov (c, d, swap s)
  | Mov_imm _ | Load _ | Load_argument _ | Load_global _ | Lea_array _ | Copy_elements _ | Mul32 _ | Mul _ | Idiv _ | Div _ | Imul_imm _ | Add_imm _ | Sub_imm _ | And_imm _ | Inc _ | Dec _ | Neg _ | Shr_imm _ | Cqo
  | Store_dl_at_rsi | Zero _ | Pop _ | Lea_stack _ | Load_stack _ | Lea_message _ | Movq_from_xmm _ | Cvttsd2si _ | Trap_if _ | Addsd _ | Subsd _
  | Mulsd _ | Divsd _ | Sqrtsd _ | Ucomisd _ | Roundsd _ | Call _ | Syscall | Here _ | Jump _ | Jump_equality _ | Ret ->
      i

let as_move = function
  | Mov (a, b) -> Some (a, b)
  | Mov_imm _ | Load _ | Load_argument _ | Store _ | Load_global _ | Store_global _ | Lea_array _ | Load_memory _ | Store_memory _ | Cmp_memory _
  | Load_element _ | Store_element _ | Load_f64_element _ | Store_f64_element _ | Copy_elements _ | Add _ | Sub _ | Imul _ | Imul_imm _ | Cmov _
  | Add32 _ | Sub32 _ | Mul32 _ | Add_imm _ | Sub_imm _ | And_imm _ | Cmp _ | Cmp_imm _ | Test _ | Zero _ | Inc _ | Dec _ | Neg _ | Cqo | Idiv _
  | Mul _ | Div _ | Push _ | Pop _ | Store_dl_at_rsi | Lea_stack _ | Load_stack _ | Lea_message _ | Jump _ | Jump_equality _ | Trap_if _
  | Movq_to_xmm _ | Movq_from_xmm _ | Addsd _ | Subsd _ | Mulsd _ | Divsd _ | Sqrtsd _ | Ucomisd _ | Cvtsi2sd _ | Roundsd _ | Cvttsd2si _
  | Shr_imm _ | Or _ | Xor _ | And _ | Store_stack _ | Load_limb _ | Store_limb _ | Load_byte _ | Store_byte _ | Here _ | Call _ | Ret | Syscall ->
      None

let on_home s home = function
  | Inc r when r = s -> Some (Inc home)
  | Dec r when r = s -> Some (Dec home)
  | Add_imm (r, n) when r = s -> Some (Add_imm (home, n))
  | Sub_imm (r, n) when r = s -> Some (Sub_imm (home, n))
  | Imul_imm (r, n) when r = s -> Some (Imul_imm (home, n))
  | Mov _ | Mov_imm _ | Load _ | Load_argument _ | Store _ | Load_global _ | Store_global _ | Lea_array _ | Load_memory _ | Store_memory _ | Cmp_memory _
  | Load_element _ | Store_element _ | Load_f64_element _ | Store_f64_element _ | Copy_elements _ | Add _ | Sub _ | Imul _ | Imul_imm _ | Cmov _
  | Add32 _ | Sub32 _ | Mul32 _ | Add_imm _ | Sub_imm _ | And_imm _ | Cmp _ | Cmp_imm _ | Test _ | Zero _ | Inc _ | Dec _ | Neg _ | Cqo | Idiv _
  | Mul _ | Div _ | Push _ | Pop _ | Store_dl_at_rsi | Lea_stack _ | Load_stack _ | Lea_message _ | Jump _ | Jump_equality _ | Trap_if _
  | Movq_to_xmm _ | Movq_from_xmm _ | Addsd _ | Subsd _ | Mulsd _ | Divsd _ | Sqrtsd _ | Ucomisd _ | Cvtsi2sd _ | Roundsd _ | Cvttsd2si _
  | Shr_imm _ | Or _ | Xor _ | And _ | Store_stack _ | Load_limb _ | Store_limb _ | Load_byte _ | Store_byte _ | Here _ | Call _ | Ret | Syscall -> None

let is_trap = function
  | Trap_if _ -> true
  | Mov _ | Mov_imm _ | Load _ | Load_argument _ | Store _ | Load_global _ | Store_global _ | Lea_array _ | Load_memory _ | Store_memory _ | Cmp_memory _
  | Load_element _ | Store_element _ | Load_f64_element _ | Store_f64_element _ | Copy_elements _ | Add _ | Sub _ | Imul _ | Imul_imm _ | Cmov _
  | Add32 _ | Sub32 _ | Mul32 _ | Add_imm _ | Sub_imm _ | And_imm _ | Cmp _ | Cmp_imm _ | Test _ | Zero _ | Inc _ | Dec _ | Neg _ | Cqo | Idiv _
  | Mul _ | Div _ | Push _ | Pop _ | Store_dl_at_rsi | Lea_stack _ | Load_stack _ | Lea_message _ | Jump _ | Jump_equality _
  | Movq_to_xmm _ | Movq_from_xmm _ | Addsd _ | Subsd _ | Mulsd _ | Divsd _ | Sqrtsd _ | Ucomisd _ | Cvtsi2sd _ | Roundsd _ | Cvttsd2si _
  | Shr_imm _ | Or _ | Xor _ | And _ | Store_stack _ | Load_limb _ | Store_limb _ | Load_byte _ | Store_byte _ | Here _ | Call _ | Ret | Syscall ->
      false

type annotated = { instr : instr; live_after : int }

let annotated code =
  let live = registers_live_after_each_instruction (Array.of_list code) in
  List.mapi (fun k instr -> { instr; live_after = live.(k) }) code

let dead_after s e = e.live_after land bit s = 0

let rec moves_straight_back_dropped = function
  | [] -> []
  | first :: rest -> (
      match (as_move first, rest) with
      | Some (a, b), next :: after when as_move next = Some (b, a) -> moves_straight_back_dropped (first :: after)
      | (Some _ | None), _ -> first :: moves_straight_back_dropped rest)

let scratch_from_home e = match as_move e.instr with Some (s, home) when List.mem s scratch && List.mem home pool -> Some (s, home) | Some _ | None -> None

let rec homes_updated_in_place = function
  | [] -> []
  | e :: rest -> (
      let stored s home store = as_move store.instr = Some (home, s) && dead_after s store in
      match (scratch_from_home e, rest) with
      | Some (s, home), update :: trap :: store :: after when is_trap trap.instr && stored s home store -> (
          match on_home s home update.instr with
          | Some changed -> { update with instr = changed } :: trap :: homes_updated_in_place after
          | None -> e :: homes_updated_in_place rest)
      | Some (s, home), update :: store :: after when stored s home store -> (
          match on_home s home update.instr with
          | Some changed -> { update with instr = changed } :: homes_updated_in_place after
          | None -> e :: homes_updated_in_place rest)
      | (Some _ | None), _ -> e :: homes_updated_in_place rest)

let rec read_until_dead s home = function
  | [] -> None
  | e :: rest -> (
      match here e.instr with
      | Some _ -> None
      | None ->
          let { reads; writes } = touched_by e.instr in
          let renamed = if List.mem s reads then read_through s home e.instr else e.instr in
          let alive = not (dead_after s e) && not (List.mem s writes) in
          if List.mem s (touched_by renamed).reads || (List.mem home writes && alive) then None
          else if not alive then Some ({ e with instr = renamed } :: rest)
          else
            match flow_of e.instr with
            | Falls_through -> Option.map (fun later -> { e with instr = renamed } :: later) (read_until_dead s home rest)
            | Jumps_to _ | Branches_to _ | Ends -> None)

let rec home_reads_forwarded = function
  | [] -> []
  | e :: rest -> (
      match scratch_from_home e with
      | Some (s, home) -> (
          match read_until_dead s home rest with
          | Some renamed -> home_reads_forwarded renamed
          | None -> e :: home_reads_forwarded rest)
      | None -> e :: home_reads_forwarded rest)

let loaded_into home = function
  | Load_argument (_, k) -> Some (Load_argument (home, k))
  | Load (_, slot) -> Some (Load (home, slot))
  | Load_global (_, g) -> Some (Load_global (home, g))
  | Mov_imm (_, n) -> Some (Mov_imm (home, n))
  | Mov _ | Store _ | Store_global _ | Lea_array _ | Load_memory _ | Store_memory _ | Cmp_memory _
  | Load_element _ | Store_element _ | Load_f64_element _ | Store_f64_element _ | Copy_elements _ | Add _ | Sub _ | Imul _ | Imul_imm _ | Cmov _
  | Add32 _ | Sub32 _ | Mul32 _ | Add_imm _ | Sub_imm _ | And_imm _ | Cmp _ | Cmp_imm _ | Test _ | Zero _ | Inc _ | Dec _ | Neg _ | Cqo | Idiv _
  | Mul _ | Div _ | Push _ | Pop _ | Store_dl_at_rsi | Lea_stack _ | Load_stack _ | Lea_message _ | Jump _ | Jump_equality _ | Trap_if _
  | Movq_to_xmm _ | Movq_from_xmm _ | Addsd _ | Subsd _ | Mulsd _ | Divsd _ | Sqrtsd _ | Ucomisd _ | Cvtsi2sd _ | Roundsd _ | Cvttsd2si _
  | Shr_imm _ | Or _ | Xor _ | And _ | Store_stack _ | Load_limb _ | Store_limb _ | Load_byte _ | Store_byte _ | Here _ | Call _ | Ret | Syscall ->
      None

let rec loads_straight_into_homes = function
  | [] -> []
  | e :: rest -> (
      match rest with
      | store :: after -> (
          match as_move store.instr with
          | Some (home, s) when List.mem home pool && List.mem s scratch && dead_after s store && (touched_by e.instr).writes = [ s ] -> (
              match loaded_into home e.instr with
              | Some loaded -> { e with instr = loaded } :: loads_straight_into_homes after
              | None -> e :: loads_straight_into_homes rest)
          | Some _ | None -> e :: loads_straight_into_homes rest)
      | [] -> [ e ])

let homes_read_in_place code =
  let instrs annotated_code = List.map (fun e -> e.instr) annotated_code in
  let code = moves_straight_back_dropped code in
  let code = instrs (loads_straight_into_homes (annotated code)) in
  let code = instrs (homes_updated_in_place (annotated code)) in
  instrs (home_reads_forwarded (annotated code))

let registers code =
  let held = homes code in
  (held, homes_read_in_place (List.map (homed held) code))

let parameter_slot = function
  | Check.Scalar_parameter local -> slot local
  | Check.Array_parameter local -> Slot (Check.Frame_slot.index (Check.Array_local.frame_slot local))

let kava_function f =
  let parameters = Check.function_parameters f in
  let base = Check.function_locals f in
  let hoisted = Check.function_most_indexed f in
  let h = fresh [] in
  let body =
    match f with
    | Check.Valued { id = _; body = Check.Valued_returns_anywhere body } -> fst (in_order (statement base returned h) 0 body)
    | Check.Void { id = _; body = Check.Void_returns_anywhere body } -> fst (in_order (statement base left h) 0 body)
    | Check.Valued { id = _; body = Check.Valued_returns_at_end { statements = body; gives } } ->
        let code, next = in_order (statement base never h) 0 body in
        code @ fst (returned h next gives)
    | Check.Void { id = _; body = Check.Void_returns_at_end body } -> fst (in_order (statement base never h) 0 body)
  in
  let copies =
    List.concat
      (List.mapi
         (fun k parameter -> [ Load_argument (Rax, List.length parameters - 1 - k); Store (parameter_slot parameter, Rax) ])
         parameters)
  in
  let frame = base + hoisted in
  let held, code = registers (copies @ body) in
  let saved =
    List.mapi (fun j home -> (Slot (frame + j), home)) (List.filter (fun home -> List.exists (fun (_, h) -> h = home) held) pool)
  in
  [ Push Rbp; Mov (Rbp, Rsp); Sub_imm (Rsp, imm (8 * (frame + List.length saved))) ]
  @ List.map (fun (s, home) -> Store (s, home)) saved
  @ [ Inc Rbx; Cmp_imm (Rbx, imm Vocabulary.depth_limit); Trap_if (Greater, Vocabulary.Call_too_deep) ]
  @ code
  @ [ Here Epilogue; Dec Rbx ]
  @ List.map (fun (s, home) -> Load (home, s)) saved
  @ [ Mov (Rsp, Rbp); Pop Rbp; Ret ]

let lower inlined =
  let ({ Check.functions; main } as checked) = Check.Inlined.program inlined in
  let messages = Check.texts checked in
  {
    blocks =
      [ ( Main,
          [ Mov (Rbp, Rsp);
            Sub_imm (Rsp, imm (8 * (Check.main_locals checked + Check.main_most_indexed checked)));
            Zero Rbx ]
          @ snd (registers (fst (in_order (top (Check.main_locals checked)) 0 main)))
          @ exit_with 0 );
      ]
      @ List.map (fun c -> (Entry (Routine (Digits c)), digits c)) channels
      @ List.map (fun t -> (Entry (Routine (Trap t)), trap_routine t)) Vocabulary.traps
      @ List.map (fun w -> (Entry (Routine (Array_push w)), push_routine w)) widths
      @ List.map (fun f -> (Entry (Defined (Check.function_index f)), kava_function f)) functions
      @ [ (Entry (Routine F64_text), f64_text) ]
      @ List.map (fun c -> (Entry (Routine (Print_f64 c)), print_f64 c)) outputs;
    messages;
    globals = Check.main_globals checked;
    arrays =
      List.map
        (function Vocabulary.Some_scalar scalar, length -> { width = scalar_width scalar; slots = reserved length })
        (Check.main_arrays checked);
  }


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


let rec instruction i =
  let b = Buffer.create 16 in
  let byte n = Buffer.add_char b (Char.chr n) in
  let int32 n = Buffer.add_int32_le b (Int32.of_int n) in
  let rex ~w ~r ~x ~base = 0x40 lor (w lsl 3) lor (r lsl 2) lor (x lsl 1) lor base in
  let wide ~r ~x ~base = byte (rex ~w:1 ~r ~x ~base) in
  let narrow ~r ~x ~base = if r lor x lor base <> 0 then byte (rex ~w:0 ~r ~x ~base) in
  let register_pair op dst src =
    wide ~r:(high src) ~x:0 ~base:(high dst);
    byte op;
    byte (0xc0 lor (low src lsl 3) lor low dst)
  in
  let extended op extension reg =
    wide ~r:0 ~x:0 ~base:(high reg);
    byte op;
    byte (0xc0 lor (extension lsl 3) lor low reg)
  in
  let immediate extension reg n =
    extended 0x81 extension reg;
    Buffer.add_int32_le b (Imm32.to_int32 n)
  in
  let frame_operand op reg (Slot s) =
    wide ~r:(high reg) ~x:0 ~base:0;
    byte op;
    byte (0x85 lor (low reg lsl 3));
    int32 (-8 * (s + 1))
  in
  let rip_relative op reg place =
    wide ~r:(high reg) ~x:0 ~base:0;
    byte op;
    byte (0x05 lor (low reg lsl 3));
    int32 0;
    Some place
  in
  let stack_relative op reg disp =
    wide ~r:(high reg) ~x:0 ~base:0;
    byte op;
    byte (0x84 lor (low reg lsl 3));
    byte 0x24;
    int32 disp
  in
  let addressed op reg memory =
    let header base displacement =
      wide ~r:(high reg) ~x:0 ~base:(high base);
      byte op;
      byte (0x44 lor (low reg lsl 3));
      byte (0x20 lor low base);
      byte displacement
    in
    match memory with
    | Length_at base -> header base length_at
    | Capacity_at base -> header base capacity_at
    | Elements_at base -> header base elements_at
  in
  let element_operand field base index w =
    byte (0x44 lor (low field lsl 3));
    byte ((scale w lsl 6) lor (low index lsl 3) lor low base);
    byte 0
  in
  let displaced field base disp =
    byte (0x80 lor (low field lsl 3) lor low base);
    if low base = low Rsp then byte 0x24;
    int32 disp
  in
  let encoded i = Buffer.add_string b (fst (instruction i)) in
  let based = function
    | Hoisted_home home -> home
    | Hoisted { slot; pointer } ->
        encoded (Load (pointer, slot));
        pointer
    | Behind_header { header; pointer } ->
        encoded (Load_memory (pointer, Elements_at header));
        pointer
  in
  let load_element into base index load =
    let r = high into and x = high index and bb = high base in
    (match load with
    | Zero_extended_byte ->
        wide ~r ~x ~base:bb;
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
    element_operand into base index (load_width load)
  in
  let store_element from base index w =
    let r = high from and x = high index and bb = high base in
    (match w with
    | One ->
        byte (rex ~w:0 ~r ~x ~base:bb);
        byte 0x88
    | Four ->
        narrow ~r ~x ~base:bb;
        byte 0x89
    | Eight ->
        wide ~r ~x ~base:bb;
        byte 0x89);
    element_operand from base index w
  in
  let xmm = function Xmm0 -> 0 | Xmm1 -> 1 | Xmm2 -> 2 | Xmm3 -> 3 | Xmm4 -> 4 | Xmm5 -> 5 | Xmm6 -> 6 | Xmm7 -> 7 in
  let sse_pair prefix op a c =
    byte prefix;
    byte 0x0f;
    byte op;
    byte (0xc0 lor (xmm a lsl 3) lor xmm c)
  in
  let sse_with_register prefix op ~field ~rm ~r ~rm_high =
    byte prefix;
    wide ~r ~x:0 ~base:rm_high;
    byte 0x0f;
    byte op;
    byte (0xc0 lor (field lsl 3) lor rm)
  in
  let f64_element op x elements index =
    let base = based elements in
    byte 0xf2;
    narrow ~r:0 ~x:(high index) ~base:(high base);
    byte 0x0f;
    byte op;
    byte (0x44 lor (xmm x lsl 3));
    byte ((scale Eight lsl 6) lor (low index lsl 3) lor low base);
    byte 0
  in
  let short_code condition = match condition_code condition with Some code -> code - 0x10 | None -> 0xeb in
  let jump condition place =
    match condition_code condition with
    | None ->
        byte 0xe9;
        int32 0;
        Some place
    | Some code ->
        byte 0x0f;
        byte code;
        int32 0;
        Some place
  in
  let target =
    match i with
    | Mov_imm (reg, n) ->
        wide ~r:0 ~x:0 ~base:(high reg);
        byte (0xb8 lor low reg);
        Buffer.add_int64_le b n;
        None
    | Mov (dst, src) ->
        register_pair 0x89 dst src;
        None
    | Load (reg, s) ->
        frame_operand 0x8b reg s;
        None
    | Store (s, reg) ->
        frame_operand 0x89 reg s;
        None
    | Load_argument (reg, k) ->
        wide ~r:(high reg) ~x:0 ~base:0;
        byte 0x8b;
        byte (0x85 lor (low reg lsl 3));
        int32 (16 + (8 * k));
        None
    | Add (dst, src) ->
        register_pair 0x01 dst src;
        None
    | Sub (dst, src) ->
        register_pair 0x29 dst src;
        None
    | Imul (dst, src) ->
        wide ~r:(high dst) ~x:0 ~base:(high src);
        byte 0x0f;
        byte 0xaf;
        byte (0xc0 lor (low dst lsl 3) lor low src);
        None
    | Add32 (dst, src) ->
        narrow ~r:(high src) ~x:0 ~base:(high dst);
        byte 0x01;
        byte (0xc0 lor (low src lsl 3) lor low dst);
        None
    | Sub32 (dst, src) ->
        narrow ~r:(high src) ~x:0 ~base:(high dst);
        byte 0x29;
        byte (0xc0 lor (low src lsl 3) lor low dst);
        None
    | Mul32 reg ->
        narrow ~r:0 ~x:0 ~base:(high reg);
        byte 0xf7;
        byte (0xc0 lor (4 lsl 3) lor low reg);
        None
    | Cmov (condition, dst, src) -> (
        match condition_code condition with
        | None ->
            register_pair 0x89 dst src;
            None
        | Some code ->
            wide ~r:(high dst) ~x:0 ~base:(high src);
            byte 0x0f;
            byte (code - 0x40);
            byte (0xc0 lor (low dst lsl 3) lor low src);
            None)
    | Imul_imm (reg, n) ->
        wide ~r:(high reg) ~x:0 ~base:(high reg);
        byte 0x69;
        byte (0xc0 lor (low reg lsl 3) lor low reg);
        Buffer.add_int32_le b (Imm32.to_int32 n);
        None
    | Add_imm (reg, n) ->
        immediate 0 reg n;
        None
    | Sub_imm (reg, n) ->
        immediate 5 reg n;
        None
    | And_imm (reg, n) ->
        immediate 4 reg n;
        None
    | Cmp (x, y) ->
        register_pair 0x39 x y;
        None
    | Cmp_imm (reg, n) ->
        immediate 7 reg n;
        None
    | Test (x, y) ->
        register_pair 0x85 x y;
        None
    | Zero reg ->
        narrow ~r:(high reg) ~x:0 ~base:(high reg);
        byte 0x31;
        byte (0xc0 lor (low reg lsl 3) lor low reg);
        None
    | Inc reg ->
        extended 0xff 0 reg;
        None
    | Dec reg ->
        extended 0xff 1 reg;
        None
    | Neg reg ->
        extended 0xf7 3 reg;
        None
    | Cqo ->
        byte 0x48;
        byte 0x99;
        None
    | Idiv reg ->
        extended 0xf7 7 reg;
        None
    | Mul reg ->
        extended 0xf7 4 reg;
        None
    | Div reg ->
        extended 0xf7 6 reg;
        None
    | Push reg ->
        narrow ~r:0 ~x:0 ~base:(high reg);
        byte (0x50 lor low reg);
        None
    | Pop reg ->
        narrow ~r:0 ~x:0 ~base:(high reg);
        byte (0x58 lor low reg);
        None
    | Store_dl_at_rsi ->
        byte 0x88;
        byte (0x10 lor low Rsi);
        None
    | Load_stack (reg, disp) ->
        stack_relative 0x8b reg disp;
        None
    | Lea_stack (reg, disp) ->
        stack_relative 0x8d reg disp;
        None
    | Lea_message (reg, text) -> rip_relative 0x8d reg (Message text)
    | Load_global (reg, g) -> rip_relative 0x8b reg (Global_slot g)
    | Store_global (g, reg) -> rip_relative 0x89 reg (Global_slot g)
    | Lea_array (reg, k) -> rip_relative 0x8d reg (Array_place k)
    | Load_memory (reg, memory) ->
        addressed 0x8b reg memory;
        None
    | Store_memory (memory, reg) ->
        addressed 0x89 reg memory;
        None
    | Cmp_memory (reg, memory) ->
        addressed 0x3b reg memory;
        None
    | Load_element { into; elements; index; load } ->
        load_element into (based elements) index load;
        None
    | Store_element { elements; index; from; width = w } ->
        store_element from (based elements) index w;
        None
    | Load_f64_element { into; elements; index } ->
        f64_element 0x10 into elements index;
        None
    | Store_f64_element { elements; index; from } ->
        f64_element 0x11 from elements index;
        None
    | Copy_elements { header; block; pointer; counter; value; width = w } ->
        encoded (Load_memory (pointer, Elements_at header));
        encoded (Zero counter);
        let top = Buffer.length b in
        load_element value pointer counter (width_load w);
        store_element value block counter w;
        encoded (Inc counter);
        encoded (Cmp_memory (counter, Length_at header));
        byte 0x0f;
        byte 0x82;
        int32 (top - (Buffer.length b + 4));
        None
    | Jump (condition, label) -> jump condition (Inner label)
    | Jump_equality (Ordered_equal, label) ->
        byte (short_code Parity);
        byte 0x06;
        jump Equal (Inner label)
    | Jump_equality (Unordered_or_unequal, label) ->
        byte (short_code Parity);
        byte 0x02;
        byte (short_code Equal);
        byte 0x05;
        jump Always (Inner label)
    | Movq_to_xmm (x, reg) ->
        sse_with_register 0x66 0x6e ~field:(xmm x) ~rm:(low reg) ~r:0 ~rm_high:(high reg);
        None
    | Movq_from_xmm (reg, x) ->
        sse_with_register 0x66 0x7e ~field:(xmm x) ~rm:(low reg) ~r:0 ~rm_high:(high reg);
        None
    | Addsd (a, c) ->
        sse_pair 0xf2 0x58 a c;
        None
    | Subsd (a, c) ->
        sse_pair 0xf2 0x5c a c;
        None
    | Mulsd (a, c) ->
        sse_pair 0xf2 0x59 a c;
        None
    | Divsd (a, c) ->
        sse_pair 0xf2 0x5e a c;
        None
    | Sqrtsd (a, c) ->
        sse_pair 0xf2 0x51 a c;
        None
    | Ucomisd (a, c) ->
        sse_pair 0x66 0x2e a c;
        None
    | Cvtsi2sd (x, reg) ->
        sse_with_register 0xf2 0x2a ~field:(xmm x) ~rm:(low reg) ~r:0 ~rm_high:(high reg);
        None
    | Roundsd (a, c) ->
        byte 0x66;
        byte 0x0f;
        byte 0x3a;
        byte 0x0b;
        byte (0xc0 lor (xmm a lsl 3) lor xmm c);
        byte 0x00;
        None
    | Cvttsd2si (reg, x) ->
        sse_with_register 0xf2 0x2c ~field:(low reg) ~rm:(xmm x) ~r:(high reg) ~rm_high:0;
        None
    | Shr_imm (reg, n) ->
        extended 0xc1 5 reg;
        byte n;
        None
    | Or (dst, src) ->
        register_pair 0x09 dst src;
        None
    | Xor (dst, src) ->
        register_pair 0x31 dst src;
        None
    | And (dst, src) ->
        register_pair 0x21 dst src;
        None
    | Store_stack (disp, reg) ->
        stack_relative 0x89 reg disp;
        None
    | Load_limb (reg, index) ->
        wide ~r:(high reg) ~x:(high index) ~base:0;
        byte 0x8b;
        byte (0x04 lor (low reg lsl 3));
        byte (0xc0 lor (low index lsl 3) lor low Rsp);
        None
    | Store_limb (index, reg) ->
        wide ~r:(high reg) ~x:(high index) ~base:0;
        byte 0x89;
        byte (0x04 lor (low reg lsl 3));
        byte (0xc0 lor (low index lsl 3) lor low Rsp);
        None
    | Load_byte (reg, base, disp) ->
        wide ~r:(high reg) ~x:0 ~base:(high base);
        byte 0x0f;
        byte 0xb6;
        displaced reg base disp;
        None
    | Store_byte (base, disp, reg) ->
        byte (rex ~w:0 ~r:(high reg) ~x:0 ~base:(high base));
        byte 0x88;
        displaced reg base disp;
        None
    | Trap_if (condition, trap) -> jump condition (Callee (Routine (Trap trap)))
    | Call callee ->
        byte 0xe8;
        int32 0;
        Some (Callee callee)
    | Here _ -> None
    | Ret ->
        byte 0xc3;
        None
    | Syscall ->
        byte 0x0f;
        byte 0x05;
        None
  in
  (Buffer.contents b, target)

let base = 0x400000
let page = 0x1000

let encode { blocks; messages; globals; arrays } =
  let array_starts, memory =
    List.fold_left
      (fun (starts, at) { width = w; slots } -> (at :: starts, (at + header_bytes + (width_bytes w * slots) + 7) / 8 * 8))
      ([], 8 * globals) arrays
  in
  let array_starts = List.rev array_starts in
  let segments = if memory = 0 then 1 else 2 in
  let headers = 64 + (56 * segments) in
  let encoded = List.map (fun (entry, instrs) -> (entry, List.map (fun i -> (here i, instruction i)) instrs)) blocks in
  let length pieces = List.fold_left (fun total (_, (bytes, _)) -> total + String.length bytes) 0 pieces in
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
  List.iter
    (fun (_, pieces) ->
      let labels = Hashtbl.create 16 in
      ignore
        (List.fold_left
           (fun at (label, (bytes, _)) ->
             Option.iter (fun l -> Hashtbl.replace labels l at) label;
             at + String.length bytes)
           (Buffer.length code) pieces);
      let locate = function
        | Callee callee -> Hashtbl.find starts (Entry callee)
        | Inner label -> Hashtbl.find labels label
        | Message t -> Hashtbl.find placed t
        | Global_slot (Global k) -> globals_at - headers + (8 * k)
        | Array_place k -> globals_at - headers + List.nth array_starts k
      in
      List.iter
        (fun (_, (bytes, target)) ->
          match target with
          | None -> Buffer.add_string code bytes
          | Some place ->
              let after = Buffer.length code + String.length bytes in
              Buffer.add_string code (String.sub bytes 0 (String.length bytes - 4));
              Buffer.add_int32_le code (Int32.of_int (locate place - after)))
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
  Buffer.contents elf

let run inlined = encode (lower inlined)
