open Machine
open Assemble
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

