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

open Encode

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

