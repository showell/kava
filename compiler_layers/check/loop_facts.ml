open Vocabulary
open Checked

module Walk_block_to_list_the_arrays_it_indexes_and_learn_whether_any_length_can_change = struct
  let rec operand : type k. k operand -> touch list = function
    | Constant _ | F64_constant _ | Read _ | Read_global _ | Length _ -> []
    | Sqrt argument -> expr argument
    | To_f64 argument -> expr argument
    | Rounded_to_i64 { argument; rounding = _ } -> expr argument
    | Negate negated -> arithmetic negated
    | Widened { argument; wider = _ } -> expr argument
    | Index_proved proof -> [ Indexes (Some_held (Proof.held proof)) ]
    | Index { held; index } -> Indexes (Some_held held) :: arithmetic index
    | Call { func = _; arguments } -> Changes_length :: List.concat_map argument arguments
    | Chosen { condition = tested; chosen; otherwise } -> condition tested @ expr chosen @ expr otherwise

  and argument = function
    | Scalar_argument { parameter = _; value } -> expr value
    | Array_argument { parameter = _; array } -> array_expr array

  and array_expr : type k. k array_expr -> touch list = function
    | Held _ -> []
    | Choose_held { condition = tested; chosen; otherwise } -> condition tested @ array_expr chosen @ array_expr otherwise

  and arithmetic : type k. k arithmetic -> touch list = function
    | Operand o -> operand o
    | Binary (_, left, right) -> arithmetic left @ arithmetic right

  and expr : type k. k expr -> touch list = function
    | Arithmetic s -> arithmetic s
    | Choose { condition = tested; chosen; otherwise } -> condition tested @ expr chosen @ expr otherwise

  and comparison = function Compare (_, left, right) -> arithmetic left @ arithmetic right

  and condition = function
    | Compared compared -> comparison compared
    | And (left, right) | Or (left, right) -> condition left @ condition right
    | Not negated -> condition negated

  let rec step : type r k j. (r -> k expr list) -> (r, j) step -> touch list =
   fun values -> function
    | Print { ending = _; value } -> expr value
    | Draw_line { x1; y1; x2; y2 } -> expr x1 @ expr y1 @ expr x2 @ expr y2
    | Assign { local = _; value } -> expr value
    | Assign_index { held; index; value } -> (Indexes (Some_held held) :: arithmetic index) @ expr value
    | Assign_proved { proof; value } -> Indexes (Some_held (Proof.held proof)) :: expr value
    | Push { held = _; value } -> expr value @ [ Changes_length ]
    | Expect { at = _; relation = _; actual; expected } -> arithmetic actual @ arithmetic expected
    | If { condition = tested; chosen; otherwise } ->
        condition tested @ List.concat_map (statement values) chosen @ List.concat_map (statement values) otherwise
    | Run { func = _; arguments } -> List.concat_map argument arguments @ [ Changes_length ]
    | Return r -> List.concat_map expr (values r)
    | Loop_jump _ -> []
    | Loop (While { condition = tested; body }) -> condition tested @ List.concat_map (looped values) body
    | Loop (Range { counter = _; limit = _; lo; hi; body; lengths = _; guard = _ }) ->
        arithmetic lo @ arithmetic hi @ List.concat_map (looped values) body

  and looped : type r k j. (r -> k expr list) -> (r, j) looped -> touch list =
   fun values -> function Bind_each (Store { local = _; init }) -> expr init | Each s -> step values s

  and statement : type r k j. (r -> k expr list) -> (r, j) statement -> touch list =
   fun values -> function Bind (Store { local = _; init }) -> expr init | Step s -> step values s

  let walk values ?gives statements =
    let touches = List.concat_map (statement values) statements @ match gives with Some given -> expr given | None -> [] in
    if List.exists (function Changes_length -> true | Indexes _ -> false) touches then Some_length_may_change
    else
      Every_length_fixed
        (List.fold_left
           (fun indexed held -> if List.exists (same_array held) indexed then indexed else indexed @ [ held ])
           []
           (List.filter_map (function Indexes held -> Some held | Changes_length -> None) touches))
end

let by_counter counter index =
  match index with
  | Operand (Read l) -> local_slot l = local_slot counter
  | Operand (Constant _ | Read_global _ | Length _ | Call _ | Index _ | Index_proved _ | Widened _ | Rounded_to_i64 _ | Negate _ | Chosen _) | Binary _ -> false

module Walk_loop_body_to_find_the_first_array_it_indexes_by_the_counter_without_a_proof = struct
  let rec operand : type k. integer_valued Local.t -> k operand -> some_held list =
   fun counter -> function
    | Constant _ | F64_constant _ | Read _ | Read_global _ | Length _ | Index_proved _ -> []
    | Sqrt argument -> expr counter argument
    | To_f64 argument -> expr counter argument
    | Rounded_to_i64 { argument; rounding = _ } -> expr counter argument
    | Negate negated -> arithmetic counter negated
    | Widened { argument; wider = _ } -> expr counter argument
    | Index { held; index } -> (if by_counter counter index then [ Some_held held ] else []) @ arithmetic counter index
    | Call { func = _; arguments } -> List.concat_map (argument counter) arguments
    | Chosen { condition = tested; chosen; otherwise } -> condition counter tested @ expr counter chosen @ expr counter otherwise

  and argument counter = function
    | Scalar_argument { parameter = _; value } -> expr counter value
    | Array_argument { parameter = _; array } -> array_expr counter array

  and array_expr : type k. integer_valued Local.t -> k array_expr -> some_held list =
   fun counter -> function
    | Held _ -> []
    | Choose_held { condition = tested; chosen; otherwise } ->
        condition counter tested @ array_expr counter chosen @ array_expr counter otherwise

  and arithmetic : type k. integer_valued Local.t -> k arithmetic -> some_held list =
   fun counter -> function
    | Operand o -> operand counter o
    | Binary (_, left, right) -> arithmetic counter left @ arithmetic counter right

  and expr : type k. integer_valued Local.t -> k expr -> some_held list =
   fun counter -> function
    | Arithmetic s -> arithmetic counter s
    | Choose { condition = tested; chosen; otherwise } -> condition counter tested @ expr counter chosen @ expr counter otherwise

  and comparison counter = function Compare (_, left, right) -> arithmetic counter left @ arithmetic counter right

  and condition counter = function
    | Compared compared -> comparison counter compared
    | And (left, right) | Or (left, right) -> condition counter left @ condition counter right
    | Not negated -> condition counter negated

  let rec step : type r j. integer_valued Local.t -> (r, j) step -> some_held list =
   fun counter -> function
    | Print { ending = _; value } -> expr counter value
    | Draw_line { x1; y1; x2; y2 } -> expr counter x1 @ expr counter y1 @ expr counter x2 @ expr counter y2
    | Assign { local = _; value } -> expr counter value
    | Push { held = _; value } -> expr counter value
    | Assign_index { held; index; value } ->
        (if by_counter counter index then [ Some_held held ] else []) @ arithmetic counter index @ expr counter value
    | Assign_proved { proof = _; value } -> expr counter value
    | Expect { at = _; relation = _; actual; expected } -> arithmetic counter actual @ arithmetic counter expected
    | If { condition = tested; chosen; otherwise } ->
        condition counter tested @ List.concat_map (statement counter) chosen @ List.concat_map (statement counter) otherwise
    | Run { func = _; arguments } -> List.concat_map (argument counter) arguments
    | Return _ -> []
    | Loop_jump _ -> []
    | Loop (While { condition = tested; body }) -> condition counter tested @ List.concat_map (looped counter) body
    | Loop (Range { counter = _; limit = _; lo; hi; body; lengths = _; guard = _ }) ->
        arithmetic counter lo @ arithmetic counter hi @ List.concat_map (looped counter) body

  and looped : type r j. integer_valued Local.t -> (r, j) looped -> some_held list =
   fun counter -> function Bind_each (Store { local = _; init }) -> expr counter init | Each s -> step counter s

  and statement : type r j. integer_valued Local.t -> (r, j) statement -> some_held list =
   fun counter -> function Bind (Store { local = _; init }) -> expr counter init | Step s -> step counter s

  let walk proof body =
    match List.filter (fun held -> not (same_array held (Some_held (Proof.held proof)))) (List.concat_map (looped (Proof.counter proof)) body) with
    | first :: _ -> Guarded_by (Guard.make proof first)
    | [] -> Unguarded
end

let guard_condition limit guard =
  match Guard.held guard with
  | Some_held held -> Compare (Greater_equal, Operand (Length held), Operand (Read limit))

let proving : type k. integer_valued Local.t -> some_held -> k held -> integer_valued arithmetic -> k Proof.t option =
 fun counter guarded held index ->
  match guarded with
  | Some_held guarded_held -> (
      match same_held held guarded_held with
      | Some Same -> if by_counter counter index then Some (Proof.make counter held) else None
      | None -> None)

module Walk_loop_body_to_prove_each_index_of_the_guarded_array_by_the_counter = struct
  let rec operand : type k. integer_valued Local.t -> some_held -> k operand -> k operand =
   fun counter guarded o ->
    match o with
    | Constant _ | F64_constant _ | Read _ | Read_global _ | Length _ | Index_proved _ -> o
    | Sqrt argument -> Sqrt (expr counter guarded argument)
    | To_f64 argument -> To_f64 (expr counter guarded argument)
    | Widened { argument; wider } -> Widened { argument = expr counter guarded argument; wider }
    | Rounded_to_i64 { argument; rounding } -> Rounded_to_i64 { argument = expr counter guarded argument; rounding }
    | Negate negated -> Negate (arithmetic counter guarded negated)
    | Index { held; index } -> (
        match proving counter guarded held index with
        | Some proof -> Index_proved proof
        | None -> Index { held; index = arithmetic counter guarded index })
    | Call { func; arguments } -> Call { func; arguments = List.map (argument counter guarded) arguments }
    | Chosen { condition = tested; chosen; otherwise } ->
        Chosen { condition = condition counter guarded tested; chosen = expr counter guarded chosen; otherwise = expr counter guarded otherwise }

  and argument counter guarded = function
    | Scalar_argument { parameter; value } -> Scalar_argument { parameter; value = expr counter guarded value }
    | Array_argument { parameter; array } -> Array_argument { parameter; array = array_expr counter guarded array }

  and array_expr : type k. integer_valued Local.t -> some_held -> k array_expr -> k array_expr =
   fun counter guarded chosen ->
    match chosen with
    | Held _ -> chosen
    | Choose_held { condition = tested; chosen; otherwise } ->
        Choose_held
          {
            condition = condition counter guarded tested;
            chosen = array_expr counter guarded chosen;
            otherwise = array_expr counter guarded otherwise;
          }

  and arithmetic : type k. integer_valued Local.t -> some_held -> k arithmetic -> k arithmetic =
   fun counter guarded -> function
    | Operand o -> Operand (operand counter guarded o)
    | Binary (operator, left, right) -> Binary (operator, arithmetic counter guarded left, arithmetic counter guarded right)

  and expr : type k. integer_valued Local.t -> some_held -> k expr -> k expr =
   fun counter guarded -> function
    | Arithmetic s -> Arithmetic (arithmetic counter guarded s)
    | Choose { condition = tested; chosen; otherwise } ->
        Choose
          {
            condition = condition counter guarded tested;
            chosen = expr counter guarded chosen;
            otherwise = expr counter guarded otherwise;
          }

  and comparison counter guarded = function
    | Compare (relation, left, right) -> Compare (relation, arithmetic counter guarded left, arithmetic counter guarded right)

  and condition counter guarded = function
    | Compared compared -> Compared (comparison counter guarded compared)
    | And (left, right) -> And (condition counter guarded left, condition counter guarded right)
    | Or (left, right) -> Or (condition counter guarded left, condition counter guarded right)
    | Not negated -> Not (condition counter guarded negated)

  let rec step : type r j. integer_valued Local.t -> some_held -> (r, j) step -> (r, j) step =
   fun counter guarded -> function
    | Print { ending; value } -> Print { ending; value = expr counter guarded value }
    | Draw_line { x1; y1; x2; y2 } ->
        Draw_line
          {
            x1 = expr counter guarded x1;
            y1 = expr counter guarded y1;
            x2 = expr counter guarded x2;
            y2 = expr counter guarded y2;
          }
    | Assign { local; value } -> Assign { local; value = expr counter guarded value }
    | Push { held; value } -> Push { held; value = expr counter guarded value }
    | Assign_index { held; index; value } -> (
        match proving counter guarded held index with
        | Some proof -> Assign_proved { proof; value = expr counter guarded value }
        | None -> Assign_index { held; index = arithmetic counter guarded index; value = expr counter guarded value })
    | Assign_proved { proof; value } -> Assign_proved { proof; value = expr counter guarded value }
    | Expect { at; relation; actual; expected } ->
        Expect { at; relation; actual = arithmetic counter guarded actual; expected = arithmetic counter guarded expected }
    | If { condition = tested; chosen; otherwise } ->
        If
          {
            condition = condition counter guarded tested;
            chosen = List.map (statement counter guarded) chosen;
            otherwise = List.map (statement counter guarded) otherwise;
          }
    | Run { func; arguments } -> Run { func; arguments = List.map (argument counter guarded) arguments }
    | Return _ as r -> r
    | Loop_jump _ as jumped -> jumped
    | Loop (While { condition = tested; body }) ->
        Loop (While { condition = condition counter guarded tested; body = List.map (looped counter guarded) body })
    | Loop (Range { counter = inner; limit; lo; hi; body; lengths; guard }) ->
        Loop
          (Range
             {
               counter = inner;
               limit;
               lo = arithmetic counter guarded lo;
               hi = arithmetic counter guarded hi;
               body = List.map (looped counter guarded) body;
               lengths;
               guard;
             })

  and looped : type r j. integer_valued Local.t -> some_held -> (r, j) looped -> (r, j) looped =
   fun counter guarded -> function
    | Bind_each (Store { local; init }) -> Bind_each (Store { local; init = expr counter guarded init })
    | Each s -> Each (step counter guarded s)

  and statement : type r j. integer_valued Local.t -> some_held -> (r, j) statement -> (r, j) statement =
   fun counter guarded -> function
    | Bind (Store { local; init }) -> Bind (Store { local; init = expr counter guarded init })
    | Step s -> Step (step counter guarded s)

  let walk counter guarded body = List.map (looped counter guarded) body
end

let guarded_loop ~limit guard body =
  (guard_condition limit guard, Walk_loop_body_to_prove_each_index_of_the_guarded_array_by_the_counter.walk (Guard.counter guard) (Guard.held guard) body)

let range_loop ~counter ~limit ~lo ~hi body =
  let one = match Local.scalar counter with Integer_scalar integer -> value_of integer 1L in
  let next = Arithmetic (Binary (Add, Operand (Read counter), Operand (Constant one))) in
  {
    set_counter = Store { local = counter; init = Arithmetic lo };
    set_limit = Store { local = limit; init = Arithmetic hi };
    condition = Compare (Less, Operand (Read counter), Operand (Read limit));
    body;
    step = { counter; next };
  }

module Walk_fixed_loop_body_to_mark_each_range_loop_inside_as_fixed_outside = struct
  let rec step : type r j. (r, j) step -> (r, j) step = function
    | If { condition; chosen; otherwise } -> If { condition; chosen = List.map statement chosen; otherwise = List.map statement otherwise }
    | Loop (While { condition; body }) -> Loop (While { condition; body = List.map looped body })
    | Loop (Range { counter; limit; lo; hi; body; lengths = _; guard }) ->
        Loop (Range { counter; limit; lo; hi; body = List.map looped body; lengths = Lengths_fixed_outside; guard })
    | (Print _ | Draw_line _ | Assign _ | Assign_index _ | Assign_proved _ | Push _ | Expect _ | Run _ | Return _ | Loop_jump _) as s -> s

  and looped : type r j. (r, j) looped -> (r, j) looped = function Bind_each _ as b -> b | Each s -> Each (step s)

  and statement : type r j. (r, j) statement -> (r, j) statement = function Bind _ as b -> b | Step s -> Step (step s)

  let walk body = List.map looped body
end

let never_negative value =
  match signedness (value_integer value) with Unsigned -> true | Signed -> Int64.compare (value_bits value) 0L >= 0

let proof_of counter lo hi =
  match (lo, hi) with
  | Operand (Length _), Operand (Length held) -> Proved (Proof.make counter held)
  | Operand (Constant value), Operand (Length held) -> if never_negative value then Proved (Proof.make counter held) else Unproved counter
  | Operand (Constant _ | Length _), Operand (Constant _ | Read _ | Read_global _ | Call _ | Index _ | Index_proved _ | Widened _ | Rounded_to_i64 _ | Negate _ | Chosen _)
  | Operand (Constant _ | Length _), Binary _
  | Operand (Read _ | Read_global _ | Call _ | Index _ | Index_proved _ | Widened _ | Rounded_to_i64 _ | Negate _ | Chosen _), (Operand _ | Binary _)
  | Binary _, (Operand _ | Binary _) ->
      Unproved counter

let range_with_lengths_and_guard values ~counter ~limit ~lo ~hi range_proof body =
  let lengths = Lengths_of_its_body (Walk_block_to_list_the_arrays_it_indexes_and_learn_whether_any_length_can_change.walk values (List.map statement_of body)) in
  let body =
    match lengths with
    | Lengths_of_its_body (Every_length_fixed _) -> Walk_fixed_loop_body_to_mark_each_range_loop_inside_as_fixed_outside.walk body
    | Lengths_of_its_body Some_length_may_change | Lengths_fixed_outside -> body
  in
  let guard = match range_proof with Proved proof -> Walk_loop_body_to_find_the_first_array_it_indexes_by_the_counter_without_a_proof.walk proof body | Unproved _ -> Unguarded in
  Range { counter; limit; lo; hi; body; lengths; guard }

let function_body_lengths f =
  let walk = Walk_block_to_list_the_arrays_it_indexes_and_learn_whether_any_length_can_change.walk in
  match f with
  | Valued { id = _; body = Valued_returns_anywhere block } -> walk (fun value -> [ value ]) (returning_statements block)
  | Valued { id = _; body = Valued_returns_at_end { statements; gives } } -> walk never ~gives statements
  | Void { id = _; body = Void_returns_anywhere statements } -> walk (fun () -> []) statements
  | Void { id = _; body = Void_returns_at_end statements } -> walk never statements

type fixed_length = { global : int; length : int }
type frame = Main_frame | Function_frame of int
type reach = Pushes of some_held | Passes of { callee : int; slot : int; held : some_held }

module Walk_program_to_list_each_array_a_push_or_an_argument_reaches = struct
  let rec operand : type k. reach list -> k operand -> reach list =
   fun found -> function
    | Constant _ | F64_constant _ | Read _ | Read_global _ | Length _ | Index_proved _ -> found
    | Sqrt argument -> expr found argument
    | To_f64 argument -> expr found argument
    | Rounded_to_i64 { argument; rounding = _ } -> expr found argument
    | Negate negated -> arithmetic found negated
    | Widened { argument; wider = _ } -> expr found argument
    | Index { held = _; index } -> arithmetic found index
    | Call { func; arguments } -> List.fold_left (argument (Func.index func)) found arguments
    | Chosen { condition = tested; chosen; otherwise } -> expr (expr (condition found tested) chosen) otherwise

  and argument callee found = function
    | Scalar_argument { parameter = _; value } -> expr found value
    | Array_argument { parameter; array } -> array_expr callee (array_local_slot parameter) found array

  and array_expr : type k. int -> int -> reach list -> k array_expr -> reach list =
   fun callee slot found -> function
    | Held held -> Passes { callee; slot; held = Some_held held } :: found
    | Choose_held { condition = tested; chosen; otherwise } -> array_expr callee slot (array_expr callee slot (condition found tested) chosen) otherwise

  and arithmetic : type k. reach list -> k arithmetic -> reach list =
   fun found -> function Operand o -> operand found o | Binary (_, left, right) -> arithmetic (arithmetic found left) right

  and expr : type k. reach list -> k expr -> reach list =
   fun found -> function
    | Arithmetic a -> arithmetic found a
    | Choose { condition = tested; chosen; otherwise } -> expr (expr (condition found tested) chosen) otherwise

  and comparison found (Compare (_, left, right)) = arithmetic (arithmetic found left) right

  and condition found = function
    | Compared compared -> comparison found compared
    | And (left, right) | Or (left, right) -> condition (condition found left) right
    | Not negated -> condition found negated

  let rec step : type r k j. (r -> k expr list) -> reach list -> (r, j) step -> reach list =
   fun values found -> function
    | Print { ending = _; value } -> expr found value
    | Draw_line { x1; y1; x2; y2 } -> expr (expr (expr (expr found x1) y1) x2) y2
    | Assign { local = _; value } -> expr found value
    | Assign_index { held = _; index; value } -> expr (arithmetic found index) value
    | Assign_proved { proof = _; value } -> expr found value
    | Push { held; value } -> Pushes (Some_held held) :: expr found value
    | Expect { at = _; relation = _; actual; expected } -> arithmetic (arithmetic found actual) expected
    | If { condition = tested; chosen; otherwise } -> List.fold_left (statement values) (List.fold_left (statement values) (condition found tested) chosen) otherwise
    | Run { func; arguments } -> List.fold_left (argument (Func.index func)) found arguments
    | Return r -> List.fold_left expr found (values r)
    | Loop_jump _ -> found
    | Loop (While { condition = tested; body }) -> List.fold_left (looped values) (condition found tested) body
    | Loop (Range { counter = _; limit = _; lo; hi; body; lengths = _; guard = _ }) -> List.fold_left (looped values) (arithmetic (arithmetic found lo) hi) body

  and looped : type r k j. (r -> k expr list) -> reach list -> (r, j) looped -> reach list =
   fun values found -> function Bind_each (Store { local = _; init }) -> expr found init | Each s -> step values found s
  and statement : type r k j. (r -> k expr list) -> reach list -> (r, j) statement -> reach list =
   fun values found -> function Bind (Store { local = _; init }) -> expr found init | Step s -> step values found s

  let top found = function
    | Set_global { global = _; init } -> expr found init
    | Set_array_global { global = _; elements } -> List.fold_left expr found elements
    | Statement s -> statement never found s

  let func = function
    | Valued { id = _; body = Valued_returns_anywhere block } -> List.fold_left (statement (fun value -> [ value ])) [] (returning_statements block)
    | Valued { id = _; body = Valued_returns_at_end { statements; gives } } -> expr (List.fold_left (statement never) [] statements) gives
    | Void { id = _; body = Void_returns_anywhere statements } -> List.fold_left (statement (fun () -> [])) [] statements
    | Void { id = _; body = Void_returns_at_end statements } -> List.fold_left (statement never) [] statements

  let walk { functions; main } =
    List.map (fun reach -> (Main_frame, reach)) (List.fold_left top [] main)
    @ List.concat_map (fun f -> List.map (fun reach -> (Function_frame (function_index f), reach)) (func f)) functions
end

type array_key = Global_array of int | Frame_array of frame * int

let array_key frame (Some_held held) =
  match identity held with Global_array_identity index -> Global_array index | Parameter_identity slot -> Frame_array (frame, slot)

let fixed_lengths ({ functions = _; main } as checked) =
  let reaches = Walk_program_to_list_each_array_a_push_or_an_argument_reaches.walk checked in
  let passed_on = Hashtbl.create 16 in
  let pushed = Hashtbl.create 16 in
  let rec mark key =
    if not (Hashtbl.mem pushed key) then (
      Hashtbl.replace pushed key ();
      List.iter mark (Hashtbl.find_all passed_on key))
  in
  List.iter
    (function
      | frame, Passes { callee; slot; held } -> Hashtbl.add passed_on (Frame_array (Function_frame callee, slot)) (array_key frame held) | _, Pushes _ -> ())
    reaches;
  List.iter (function frame, Pushes held -> mark (array_key frame held) | _, Passes _ -> ()) reaches;
  List.filter_map
    (function
      | Set_array_global { global; elements } ->
          let global = Array_global.index global in
          if Hashtbl.mem pushed (Global_array global) then None else Some { global; length = List.length elements }
      | Set_global _ | Statement _ -> None)
    main
