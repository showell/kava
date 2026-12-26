type width = W32 | W64

type op =
  | Push of Int64.t
  | Load of int
  | Store of int
  | Add of width
  | Subtract of width
  | Multiply of width
  | Divide of width
  | Remainder of width
  | Print_line
  | Call of int
  | Choose_less of { chosen : op list; otherwise : op list }
  | While_less of { test : op list; body : op list }

type body = { slots : int; ops : op list }
type code = { functions : body list; main : body }
type undecodable = { at_byte : int }
type outcome = Finished of string | Trapped of string * Check.trap

let slot local = Check.Local.index local
let argument_slot = 0
let width = function Check.I32 -> W32 | Check.I64 -> W64
let integer = function W32 -> Check.I32 | W64 -> Check.I64
let width_byte = function W32 -> '\000' | W64 -> '\001'
let pushed = function Check.I32_value n -> Int64.of_int32 n | Check.I64_value n -> n

let op_of operator w =
  match operator with
  | Check.Add -> Add w
  | Check.Subtract -> Subtract w
  | Check.Multiply -> Multiply w
  | Check.Divide -> Divide w
  | Check.Remainder -> Remainder w

let rec operand = function
  | Check.Constant value -> [ Push (pushed value) ]
  | Check.Read local -> [ Load (slot local) ]
  | Check.Call { func; argument } -> expr argument @ [ Call (Check.Func.index func) ]

and arithmetic = function
  | Check.Operand o -> operand o
  | Check.Binary (operator, left, right) ->
      let w = width (Check.arithmetic_integer left) in
      arithmetic left @ arithmetic right @ [ op_of operator w ]

and expr = function
  | Check.Arithmetic s -> arithmetic s
  | Check.Choose { condition; chosen; otherwise } ->
      comparison condition @ [ Choose_less { chosen = expr chosen; otherwise = expr otherwise } ]

and comparison (Check.Less (left, right)) = arithmetic left @ arithmetic right

let store local value = expr value @ [ Store (slot local) ]

let step = function
  | Check.Print_line e -> expr e @ [ Print_line ]
  | Check.Assign { local; value } -> store local value

let statement = function
  | Check.Bind { local; init } -> store local init
  | Check.Step s -> step s
  | Check.While { condition; body } ->
      [ While_less { test = comparison condition; body = List.concat_map step body } ]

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
      | Add w ->
          Buffer.add_char bytes '\004';
          Buffer.add_char bytes (width_byte w)
      | Print_line -> Buffer.add_char bytes '\005'
      | Subtract w ->
          Buffer.add_char bytes '\006';
          Buffer.add_char bytes (width_byte w)
      | Multiply w ->
          Buffer.add_char bytes '\010';
          Buffer.add_char bytes (width_byte w)
      | Divide w ->
          Buffer.add_char bytes '\011';
          Buffer.add_char bytes (width_byte w)
      | Remainder w ->
          Buffer.add_char bytes '\012';
          Buffer.add_char bytes (width_byte w)
      | Call f ->
          Buffer.add_char bytes '\007';
          u32 bytes f
      | Choose_less { chosen; otherwise } ->
          Buffer.add_char bytes '\008';
          counted bytes chosen;
          counted bytes otherwise
      | While_less { test; body } ->
          Buffer.add_char bytes '\009';
          counted bytes test;
          counted bytes body)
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

let rec depth_after ~slots ~functions depth ops =
  match ops with
  | [] -> Some depth
  | op :: rest -> (
      let next =
        match op with
        | Push _ -> Some (depth + 1)
        | Load s -> if s < slots then Some (depth + 1) else None
        | Store s -> if s < slots && depth >= 1 then Some (depth - 1) else None
        | Add (W32 | W64)
        | Subtract (W32 | W64)
        | Multiply (W32 | W64)
        | Divide (W32 | W64)
        | Remainder (W32 | W64) ->
            if depth >= 2 then Some (depth - 1) else None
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
        | While_less { test; body } ->
            if
              depth_after ~slots ~functions depth test = Some (depth + 2)
              && depth_after ~slots ~functions depth body = Some depth
            then Some depth
            else None
      in
      match next with Some depth -> depth_after ~slots ~functions depth rest | None -> None)

let read bytes =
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
      let sized make =
        if i + 2 > stop then Error { at_byte = i }
        else
          match bytes.[i + 1] with
          | '\000' -> ops (i + 2) stop (make W32 :: acc)
          | '\001' -> ops (i + 2) stop (make W64 :: acc)
          | _ -> Error { at_byte = i + 1 }
      in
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
      | '\004' -> sized (fun w -> Add w)
      | '\005' -> simple Print_line
      | '\006' -> sized (fun w -> Subtract w)
      | '\010' -> sized (fun w -> Multiply w)
      | '\011' -> sized (fun w -> Divide w)
      | '\012' -> sized (fun w -> Remainder w)
      | '\007' -> indexed (fun n -> Call n)
      | '\008' ->
          let* chosen, after = block (i + 1) stop in
          let* otherwise, after = block after stop in
          ops after stop (Choose_less { chosen; otherwise } :: acc)
      | '\009' ->
          let* test, after = block (i + 1) stop in
          let* body, after = block after stop in
          ops after stop (While_less { test; body } :: acc)
      | _ -> Error { at_byte = i }
  and block i stop =
    let* size = u32_at i in
    if i + 4 + size > stop then Error { at_byte = i }
    else
      let* found = ops (i + 4) (i + 4 + size) [] in
      Ok (found, i + 4 + size)
  in
  let* count = u32_at 0 in
  let body ~least_slots ~ending i =
    let* slots = u32_at i in
    let* found, after = block (i + 4) length in
    if slots >= least_slots && depth_after ~slots ~functions:count 0 found = Some ending then
      Ok ({ slots; ops = found }, after)
    else Error { at_byte = i }
  in
  let rec functions i left acc =
    if left = 0 then Ok (List.rev acc, i)
    else
      let* frame, after = body ~least_slots:(argument_slot + 1) ~ending:1 i in
      functions after (left - 1) (frame :: acc)
  in
  let* functions, after = functions 4 count [] in
  let* main, after = body ~least_slots:0 ~ending:0 after in
  if after <> length then Error { at_byte = after } else Ok { functions; main }

let add_overflows a b sum = Int64.compare (Int64.logand (Int64.logxor a sum) (Int64.logxor b sum)) 0L < 0
let subtract_overflows a b difference =
  Int64.compare (Int64.logand (Int64.logxor a b) (Int64.logxor a difference)) 0L < 0

exception Trap of Check.trap

let checked w wrapped result =
  let failed =
    match w with
    | W64 -> wrapped result
    | W32 ->
        Int64.compare result (Check.least (integer w)) < 0 || Int64.compare result (Check.largest (integer w)) > 0
  in
  if failed then raise (Trap (Check.Overflow (integer w))) else result

let multiply_overflows a b product =
  if Int64.equal b (-1L) then Int64.equal a Int64.min_int
  else if Int64.equal b 0L then false
  else not (Int64.equal (Int64.div product b) a)

let quotient w a b =
  if Int64.equal b 0L then raise (Trap Check.Division_by_zero)
  else if Int64.equal b (-1L) then checked w (fun _ -> Int64.equal a Int64.min_int) (Int64.neg a)
  else Int64.div a b

let remainder a b =
  if Int64.equal b 0L then raise (Trap Check.Division_by_zero)
  else if Int64.equal b (-1L) then 0L
  else Int64.rem a b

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
    | Add w -> (
        match stack with
        | b :: a :: stack -> checked w (add_overflows a b) (Int64.add a b) :: stack
        | [ _ ] | [] -> stuck ())
    | Subtract w -> (
        match stack with
        | b :: a :: stack -> checked w (subtract_overflows a b) (Int64.sub a b) :: stack
        | [ _ ] | [] -> stuck ())
    | Multiply w -> (
        match stack with
        | b :: a :: stack -> checked w (multiply_overflows a b) (Int64.mul a b) :: stack
        | [ _ ] | [] -> stuck ())
    | Divide w -> (
        match stack with
        | b :: a :: stack -> quotient w a b :: stack
        | [ _ ] | [] -> stuck ())
    | Remainder (W32 | W64) -> (
        match stack with
        | b :: a :: stack -> remainder a b :: stack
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
              callee.(argument_slot) <- argument;
              match run (depth + 1) callee [] ops with
              | [ value ] -> value :: stack
              | [] | _ :: _ :: _ -> stuck ())
        | [] -> stuck ())
    | Choose_less { chosen; otherwise } -> (
        match stack with
        | b :: a :: stack -> run depth frame stack (if Int64.compare a b < 0 then chosen else otherwise)
        | [ _ ] | [] -> stuck ())
    | While_less { test; body } as loop -> (
        match run depth frame stack test with
        | b :: a :: stack ->
            if Int64.compare a b < 0 then step depth frame (run depth frame stack body) loop else stack
        | [ _ ] | [] -> stuck ())
  in
  match run 0 (Array.make main.slots 0L) [] main.ops with
  | _ -> Finished (Buffer.contents printed)
  | exception Trap trap -> Trapped (Buffer.contents printed, trap)
