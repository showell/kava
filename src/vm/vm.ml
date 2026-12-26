type op =
  | Push of Int64.t
  | Load of int
  | Store of int
  | Add
  | Subtract
  | Print_line
  | Call of int
  | Choose_less of { chosen : op list; otherwise : op list }

type body = { slots : int; ops : op list }
type code = { functions : body list; main : body }
type undecodable = { at_byte : int }
type outcome = Finished of string | Trapped of string * Check.trap

let slot local = Check.Local.index local

let rec operand = function
  | Check.Constant n -> [ Push n ]
  | Check.Read local -> [ Load (slot local) ]
  | Check.Call { func; argument } -> expr argument @ [ Call (Check.Func.index func) ]

and sum = function
  | Check.Operand o -> operand o
  | Check.Add (left, right) -> sum left @ operand right @ [ Add ]
  | Check.Subtract (left, right) -> sum left @ operand right @ [ Subtract ]

and expr = function
  | Check.Sum s -> sum s
  | Check.Choose { condition = Check.Less (left, right); chosen; otherwise } ->
      sum left @ sum right @ [ Choose_less { chosen = expr chosen; otherwise = expr otherwise } ]

let statement = function
  | Check.Bind { local; init } -> expr init @ [ Store (slot local) ]
  | Check.Print_line e -> expr e @ [ Print_line ]

let lower ({ Check.functions; main } as checked) =
  {
    functions =
      List.map (fun f -> { slots = Check.function_locals f; ops = expr f.Check.returns }) functions;
    main = { slots = Check.main_locals checked; ops = List.concat_map statement main };
  }

let u32 bytes n = Buffer.add_int32_le bytes (Int32.of_int n)

let rec encode_ops bytes ops =
  List.iter
    (function
      | Push n ->
          Buffer.add_char bytes '\001';
          Buffer.add_int64_le bytes n
      | Load slot ->
          Buffer.add_char bytes '\002';
          u32 bytes slot
      | Store slot ->
          Buffer.add_char bytes '\003';
          u32 bytes slot
      | Add -> Buffer.add_char bytes '\004'
      | Print_line -> Buffer.add_char bytes '\005'
      | Subtract -> Buffer.add_char bytes '\006'
      | Call f ->
          Buffer.add_char bytes '\007';
          u32 bytes f
      | Choose_less { chosen; otherwise } ->
          Buffer.add_char bytes '\008';
          counted bytes chosen;
          counted bytes otherwise)
    ops

and counted bytes ops =
  let inner = Buffer.create 64 in
  encode_ops inner ops;
  u32 bytes (Buffer.length inner);
  Buffer.add_buffer bytes inner

let encode_body bytes { slots; ops } =
  u32 bytes slots;
  counted bytes ops

let encode { functions; main } =
  let bytes = Buffer.create 256 in
  u32 bytes (List.length functions);
  List.iter (encode_body bytes) functions;
  encode_body bytes main;
  Buffer.contents bytes

let run checked = encode (lower checked)
let ( let* ) = Result.bind

let decode bytes =
  let length = String.length bytes in
  let u32_at i =
    if i < 0 || i + 4 > length then Error { at_byte = i }
    else
      let n = Int32.to_int (String.get_int32_le bytes i) in
      if n < 0 then Error { at_byte = i } else Ok n
  in
  let rec ops i stop acc =
    if i = stop then Ok (List.rev acc)
    else if i > stop then Error { at_byte = i }
    else
      let simple op = ops (i + 1) stop (op :: acc) in
      let indexed make =
        let* n = u32_at (i + 1) in
        ops (i + 5) stop (make n :: acc)
      in
      match bytes.[i] with
      | '\001' ->
          if i + 9 > stop then Error { at_byte = i }
          else ops (i + 9) stop (Push (String.get_int64_le bytes (i + 1)) :: acc)
      | '\002' -> indexed (fun n -> Load n)
      | '\003' -> indexed (fun n -> Store n)
      | '\004' -> simple Add
      | '\005' -> simple Print_line
      | '\006' -> simple Subtract
      | '\007' -> indexed (fun n -> Call n)
      | '\008' ->
          let* chosen, after = block (i + 1) stop in
          let* otherwise, after = block after stop in
          ops after stop (Choose_less { chosen; otherwise } :: acc)
      | _ -> Error { at_byte = i }
  and block i stop =
    let* size = u32_at i in
    if i + 4 + size > stop then Error { at_byte = i }
    else
      let* found = ops (i + 4) (i + 4 + size) [] in
      Ok (found, i + 4 + size)
  in
  let body i =
    let* slots = u32_at i in
    let* found, after = block (i + 4) length in
    Ok ({ slots; ops = found }, after)
  in
  let rec bodies i count acc =
    if count = 0 then Ok (List.rev acc, i)
    else
      let* found, after = body i in
      bodies after (count - 1) ((i, found) :: acc)
  in
  let* count = u32_at 0 in
  let* functions, after = bodies 4 count [] in
  let* main, after = body after in
  if after <> length then Error { at_byte = after } else Ok (functions, (after, main))

let rec depth_after ~slots ~functions depth ops =
  match ops with
  | [] -> Some depth
  | op :: rest -> (
      let next =
        match op with
        | Push _ -> Some (depth + 1)
        | Load s -> if s < slots then Some (depth + 1) else None
        | Store s -> if s < slots && depth >= 1 then Some (depth - 1) else None
        | Add | Subtract -> if depth >= 2 then Some (depth - 1) else None
        | Print_line -> if depth >= 1 then Some (depth - 1) else None
        | Call f -> if f < functions && depth >= 1 then Some depth else None
        | Choose_less { chosen; otherwise } -> (
            if depth < 2 then None
            else
              match
                ( depth_after ~slots ~functions (depth - 2) chosen,
                  depth_after ~slots ~functions (depth - 2) otherwise )
              with
              | Some a, Some b -> if a = b then Some a else None
              | Some _, None | None, Some _ | None, None -> None)
      in
      match next with Some depth -> depth_after ~slots ~functions depth rest | None -> None)

let ends_at ~functions ending at { slots; ops } =
  if depth_after ~slots ~functions 0 ops = Some ending then Ok () else Error { at_byte = at }

let read bytes =
  let* functions, (main_at, main) = decode bytes in
  let count = List.length functions in
  let parameter = Check.Local.index Check.parameter in
  let* () =
    List.fold_left
      (fun so_far (at, f) ->
        let* () = so_far in
        if f.slots <= parameter then Error { at_byte = at } else ends_at ~functions:count 1 at f)
      (Ok ()) functions
  in
  let* () = ends_at ~functions:count 0 main_at main in
  Ok { functions = List.map snd functions; main }

let add_overflows a b sum = Int64.compare (Int64.logand (Int64.logxor a sum) (Int64.logxor b sum)) 0L < 0
let subtract_overflows a b difference =
  Int64.compare (Int64.logand (Int64.logxor a b) (Int64.logxor a difference)) 0L < 0

exception Trap of Check.trap

let execute { functions; main } =
  let functions = Array.of_list functions in
  let printed = Buffer.create 64 in
  let stuck () = failwith "kava_vm: an op found too few values on the stack" in
  let rec run depth frame stack = function
    | [] -> stack
    | op :: ops -> run depth frame (step depth frame stack op) ops
  and step depth frame stack = function
    | Push n -> n :: stack
    | Load slot -> frame.(slot) :: stack
    | Store slot -> (
        match stack with
        | value :: stack ->
            frame.(slot) <- value;
            stack
        | [] -> stuck ())
    | Add -> (
        match stack with
        | b :: a :: stack ->
            let sum = Int64.add a b in
            if add_overflows a b sum then raise (Trap Check.I64_overflow) else sum :: stack
        | [ _ ] | [] -> stuck ())
    | Subtract -> (
        match stack with
        | b :: a :: stack ->
            let difference = Int64.sub a b in
            if subtract_overflows a b difference then raise (Trap Check.I64_overflow)
            else difference :: stack
        | [ _ ] | [] -> stuck ())
    | Print_line -> (
        match stack with
        | value :: stack ->
            Buffer.add_string printed (Int64.to_string value);
            Buffer.add_char printed '\n';
            stack
        | [] -> stuck ())
    | Call f -> (
        match stack with
        | argument :: stack -> (
            if depth >= Check.depth_limit then raise (Trap Check.Call_too_deep)
            else
              let { slots; ops } = functions.(f) in
              let callee = Array.make slots 0L in
              callee.(Check.Local.index Check.parameter) <- argument;
              match run (depth + 1) callee [] ops with
              | [ value ] -> value :: stack
              | [] | _ :: _ :: _ -> stuck ())
        | [] -> stuck ())
    | Choose_less { chosen; otherwise } -> (
        match stack with
        | b :: a :: stack -> run depth frame stack (if Int64.compare a b < 0 then chosen else otherwise)
        | [ _ ] | [] -> stuck ())
  in
  match run 0 (Array.make main.slots 0L) [] main.ops with
  | _ -> Finished (Buffer.contents printed)
  | exception Trap trap -> Trapped (Buffer.contents printed, trap)
