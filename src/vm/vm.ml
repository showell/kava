type op = Push of Int64.t | Load of int | Store of int | Add | Print_line
type code = { slots : int; ops : op list }
type undecodable = { at_byte : int }
type outcome = Finished of string | Trapped of string * Check.trap

let operand = function
  | Check.Constant n -> Push n
  | Check.Read local -> Load (Check.Local.index local)

let rec expr = function
  | Check.Operand o -> [ operand o ]
  | Check.Add (left, right) -> expr left @ [ operand right; Add ]

let statement = function
  | Check.Bind { local; init } -> expr init @ [ Store (Check.Local.index local) ]
  | Check.Print_line e -> expr e @ [ Print_line ]

let lower checked =
  { slots = Check.local_count checked; ops = List.concat_map statement checked }

let encode { slots; ops } =
  let bytes = Buffer.create 64 in
  Buffer.add_int32_le bytes (Int32.of_int slots);
  List.iter
    (function
      | Push n ->
          Buffer.add_char bytes '\001';
          Buffer.add_int64_le bytes n
      | Load slot ->
          Buffer.add_char bytes '\002';
          Buffer.add_int32_le bytes (Int32.of_int slot)
      | Store slot ->
          Buffer.add_char bytes '\003';
          Buffer.add_int32_le bytes (Int32.of_int slot)
      | Add -> Buffer.add_char bytes '\004'
      | Print_line -> Buffer.add_char bytes '\005')
    ops;
  Buffer.contents bytes

let run checked = encode (lower checked)

let decode_ops bytes =
  let length = String.length bytes in
  let slot_at i slots =
    if i + 4 > length then None
    else
      let slot = Int32.to_int (String.get_int32_le bytes i) in
      if slot < 0 || slot >= slots then None else Some slot
  in
  let rec go i slots acc =
    if i = length then Ok { slots; ops = List.rev acc }
    else
      match bytes.[i] with
      | '\001' when i + 9 <= length ->
          go (i + 9) slots (Push (String.get_int64_le bytes (i + 1)) :: acc)
      | '\002' -> (
          match slot_at (i + 1) slots with
          | Some slot -> go (i + 5) slots (Load slot :: acc)
          | None -> Error { at_byte = i })
      | '\003' -> (
          match slot_at (i + 1) slots with
          | Some slot -> go (i + 5) slots (Store slot :: acc)
          | None -> Error { at_byte = i })
      | '\004' -> go (i + 1) slots (Add :: acc)
      | '\005' -> go (i + 1) slots (Print_line :: acc)
      | _ -> Error { at_byte = i }
  in
  if length < 4 then Error { at_byte = 0 }
  else
    let slots = Int32.to_int (String.get_int32_le bytes 0) in
    if slots < 0 then Error { at_byte = 0 } else go 4 slots []

let needs = function Push _ | Load _ -> 0 | Store _ | Print_line -> 1 | Add -> 2
let leaves = function Push _ | Load _ -> 1 | Store _ | Print_line -> 0 | Add -> 1

let balanced { ops; _ } =
  let rec go depth = function
    | [] -> true
    | op :: rest -> depth >= needs op && go (depth - needs op + leaves op) rest
  in
  go 0 ops

let read bytes =
  match decode_ops bytes with
  | Error e -> Error e
  | Ok code -> if balanced code then Ok code else Error { at_byte = 4 }

let overflows a b sum = Int64.compare (Int64.logand (Int64.logxor a sum) (Int64.logxor b sum)) 0L < 0

let execute { slots; ops } =
  let values = Array.make slots 0L in
  let printed = Buffer.create 64 in
  let stuck () = failwith "kava_vm: an op found too few values on the stack" in
  let rec go stack = function
    | [] -> Finished (Buffer.contents printed)
    | Push n :: ops -> go (n :: stack) ops
    | Load slot :: ops -> go (values.(slot) :: stack) ops
    | Store slot :: ops -> (
        match stack with
        | value :: stack ->
            values.(slot) <- value;
            go stack ops
        | [] -> stuck ())
    | Add :: ops -> (
        match stack with
        | b :: a :: stack ->
            let sum = Int64.add a b in
            if overflows a b sum then Trapped (Buffer.contents printed, Check.I64_overflow)
            else go (sum :: stack) ops
        | [ _ ] | [] -> stuck ())
    | Print_line :: ops -> (
        match stack with
        | value :: stack ->
            Buffer.add_string printed (Int64.to_string value);
            Buffer.add_char printed '\n';
            go stack ops
        | [] -> stuck ())
  in
  go [] ops
