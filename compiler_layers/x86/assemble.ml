open Machine
open Select
open Allocate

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
