open Machine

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
