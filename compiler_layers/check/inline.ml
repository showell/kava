open Vocabulary
open Checked
open Loop_facts

type call_lists = { from_main : int list; from_each_function : int list list }

module Walk_program_to_list_the_functions_called_by_main_and_by_each_function = struct
  let rec operand : type k. k operand -> int list = function
    | Constant _ | F64_constant _ | Read _ | Read_global _ | Index_proved _ | Length _ -> []
    | Call { func; arguments } -> Func.index func :: List.concat_map argument arguments
    | Index { held = _; index } -> arithmetic index
    | Sqrt argument -> expr argument
    | To_f64 argument -> expr argument
    | Widened { argument; wider = _ } -> expr argument
    | Rounded_to_i64 { argument; rounding = _ } -> expr argument
    | Negate negated -> arithmetic negated
    | Chosen { condition = tested; chosen; otherwise } -> condition tested @ expr chosen @ expr otherwise

  and argument = function
    | Scalar_argument { parameter = _; value } -> expr value
    | Array_argument { parameter = _; array } -> array_expr array

  and array_expr : type k. k array_expr -> int list = function
    | Held _ -> []
    | Choose_held { condition = tested; chosen; otherwise } -> condition tested @ array_expr chosen @ array_expr otherwise

  and arithmetic : type k. k arithmetic -> int list = function
    | Operand o -> operand o
    | Binary (_, left, right) -> arithmetic left @ arithmetic right

  and expr : type k. k expr -> int list = function
    | Arithmetic s -> arithmetic s
    | Choose { condition = tested; chosen; otherwise } -> condition tested @ expr chosen @ expr otherwise

  and comparison = function Compare (_, left, right) -> arithmetic left @ arithmetic right

  and condition = function
    | Compared compared -> comparison compared
    | And (left, right) | Or (left, right) -> condition left @ condition right
    | Not negated -> condition negated

  let rec step : type r k j. (r -> k expr list) -> (r, j) step -> int list =
   fun values -> function
    | Print { ending = _; value } -> expr value
    | Draw_line { x1; y1; x2; y2 } -> expr x1 @ expr y1 @ expr x2 @ expr y2
    | Assign { local = _; value } -> expr value
    | Assign_index { held = _; index; value } -> arithmetic index @ expr value
    | Assign_proved { proof = _; value } -> expr value
    | Push { held = _; value } -> expr value
    | Expect { at = _; relation = _; actual; expected } -> arithmetic actual @ arithmetic expected
    | If { condition = tested; chosen; otherwise } ->
        condition tested @ List.concat_map (statement values) chosen @ List.concat_map (statement values) otherwise
    | Run { func; arguments } -> Func.index func :: List.concat_map argument arguments
    | Return r -> List.concat_map expr (values r)
    | Loop_jump _ -> []
    | Loop (While { condition = tested; body }) -> condition tested @ List.concat_map (looped values) body
    | Loop (Range { counter = _; limit = _; lo; hi; body; lengths = _; guard = _ }) ->
        arithmetic lo @ arithmetic hi @ List.concat_map (looped values) body

  and looped : type r k j. (r -> k expr list) -> (r, j) looped -> int list =
   fun values -> function Bind_each (Store { local = _; init }) -> expr init | Each s -> step values s

  and statement : type r k j. (r -> k expr list) -> (r, j) statement -> int list =
   fun values -> function Bind (Store { local = _; init }) -> expr init | Step s -> step values s

  let top = function
    | Set_global { global = _; init } -> expr init
    | Set_array_global { global = _; elements } -> List.concat_map expr elements
    | Statement s -> statement never s

  let walk ({ functions; main } : checked) =
    {
      from_main = List.concat_map top main;
      from_each_function =
        List.map
          (function
            | Valued { id = _; body = Valued_returns_anywhere block } -> List.concat_map (statement (fun value -> [ value ])) (returning_statements block)
            | Valued { id = _; body = Valued_returns_at_end { statements; gives } } -> List.concat_map (statement never) statements @ expr gives
            | Void { id = _; body = Void_returns_anywhere statements } -> List.concat_map (statement (fun () -> [])) statements
            | Void { id = _; body = Void_returns_at_end statements } -> List.concat_map (statement never) statements)
          functions;
    }
end

let reached calls roots =
  let rec reach found = function
    | [] -> found
    | index :: rest -> if List.mem index found then reach found rest else reach (found @ [ index ]) (List.nth calls.from_each_function index @ rest)
  in
  reach [] roots

let calls_itself calls index = List.mem index (List.nth calls.from_each_function index)

let below_recursion calls = reached calls (List.filter (calls_itself calls) (List.init (List.length calls.from_each_function) Fun.id))

module Walk_block_to_count_the_operations_it_does = struct
  let total count items = List.fold_left (fun sum item -> sum + count item) 0 items

  let rec operand : type k. k operand -> int = function
    | Constant _ | F64_constant _ | Read _ | Read_global _ -> 0
    | Index_proved _ | Length _ -> 1
    | Call { func = _; arguments } -> 1 + total argument arguments
    | Index { held = _; index } -> 1 + arithmetic index
    | Sqrt argument -> 1 + expr argument
    | To_f64 argument -> 1 + expr argument
    | Widened { argument; wider = _ } -> 1 + expr argument
    | Rounded_to_i64 { argument; rounding = _ } -> 1 + expr argument
    | Negate negated -> 1 + arithmetic negated
    | Chosen { condition = tested; chosen; otherwise } -> condition tested + expr chosen + expr otherwise

  and argument = function
    | Scalar_argument { parameter = _; value } -> expr value
    | Array_argument { parameter = _; array } -> array_expr array

  and array_expr : type k. k array_expr -> int = function
    | Held _ -> 0
    | Choose_held { condition = tested; chosen; otherwise } -> condition tested + array_expr chosen + array_expr otherwise

  and arithmetic : type k. k arithmetic -> int = function
    | Operand o -> operand o
    | Binary (_, left, right) -> 1 + arithmetic left + arithmetic right

  and expr : type k. k expr -> int = function
    | Arithmetic s -> arithmetic s
    | Choose { condition = tested; chosen; otherwise } -> condition tested + expr chosen + expr otherwise

  and comparison = function Compare (_, left, right) -> 1 + arithmetic left + arithmetic right

  and condition = function
    | Compared compared -> comparison compared
    | And (left, right) | Or (left, right) -> 1 + condition left + condition right
    | Not negated -> 1 + condition negated

  let rec step : type j. (nothing, j) step -> int = function
    | Print { ending = _; value } -> 1 + expr value
    | Draw_line { x1; y1; x2; y2 } -> 1 + expr x1 + expr y1 + expr x2 + expr y2
    | Assign { local = _; value } -> 1 + expr value
    | Assign_index { held = _; index; value } -> 2 + arithmetic index + expr value
    | Assign_proved { proof = _; value } -> 2 + expr value
    | Push { held = _; value } -> 1 + expr value
    | Expect { at = _; relation = _; actual; expected } -> 1 + arithmetic actual + arithmetic expected
    | If { condition = tested; chosen; otherwise } -> condition tested + total statement chosen + total statement otherwise
    | Run { func = _; arguments } -> 1 + total argument arguments
    | Return _ -> .
    | Loop_jump _ -> 1
    | Loop (While { condition = tested; body }) -> 1 + condition tested + total looped body
    | Loop (Range { counter = _; limit = _; lo; hi; body; lengths = _; guard = _ }) -> 1 + arithmetic lo + arithmetic hi + total looped body

  and looped : type j. (nothing, j) looped -> int = function Bind_each (Store { local = _; init }) -> expr init | Each s -> step s

  and statement : type j. (nothing, j) statement -> int = function Bind (Store { local = _; init }) -> expr init | Step s -> step s

  let walk body = total statement body
end

let most_operations_inlined = 45

type callers_frame = { slot : int -> int; first_free : int }

let callers_frame base arguments =
  let parameter_count = List.length arguments in
  let starts, scalars =
    List.fold_left
      (fun (starts, scalars) argument ->
        match argument with
        | Scalar_argument _ -> (starts @ [ base + scalars ], scalars + 1)
        | Array_argument _ -> (starts @ [ base + scalars ], scalars))
      ([], 0) arguments
  in
  let starts = Array.of_list starts in
  { slot = (fun slot -> if slot < parameter_count then starts.(slot) else base + scalars + slot - parameter_count); first_free = base + scalars }

type held_argument = Held_argument : { parameter : 'k Array_local.t; held : 'k held } -> held_argument

let held_arguments arguments =
  List.fold_right
    (fun argument found ->
      Option.bind found (fun rest ->
          match argument with
          | Scalar_argument _ -> Some rest
          | Array_argument { parameter; array = Held held } -> Some (Held_argument { parameter; held } :: rest)
          | Array_argument { parameter = _; array = Choose_held _ } -> None))
    arguments (Some [])

type renaming = { local : 'k. 'k Local.t -> 'k Local.t; arrays : held_argument list }
type renamed = Renamed : 'k Local.t * 'k Local.t -> renamed

let renaming_into frame arrays =
  let renamed = ref [] in
  let local : type k. k Local.t -> k Local.t =
   fun found ->
    let earlier (Renamed (original, fresh)) : k Local.t option = match Local.same original found with Some Same -> Some fresh | None -> None in
    match List.find_map earlier !renamed with
    | Some fresh -> fresh
    | None ->
        let fresh = Local.make (frame.slot (local_slot found)) (Local.scalar found) (Local.binding found) in
        renamed := Renamed (found, fresh) :: !renamed;
        fresh
  in
  { local; arrays }

module Walk_callee_body_to_renumber_its_locals_into_the_callers_frame_and_swap_its_array_parameters_for_the_arguments = struct
  let renamed_local renaming local = renaming.local local

  let held : type k. renaming -> k held -> k held =
   fun renaming found ->
    match found with
    | Global_held _ -> found
    | Local_held parameter -> (
        let argument_of (Held_argument { parameter = taken; held }) : k held option =
          match Array_local.same taken parameter with Some Same -> Some held | None -> None
        in
        match List.find_map argument_of renaming.arrays with
        | Some argument -> argument
        | None -> invalid_arg "Check: an array parameter with no argument")

  let proof renaming found = Proof.make (renamed_local renaming (Proof.counter found)) (held renaming (Proof.held found))

  let rec operand : type k. renaming -> k operand -> k operand =
   fun renaming o ->
    match o with
    | Constant _ | F64_constant _ | Read_global _ -> o
    | Read local -> Read (renamed_local renaming local)
    | Call { func; arguments } -> Call { func; arguments = List.map (argument renaming) arguments }
    | Index { held = found; index } -> Index { held = held renaming found; index = arithmetic renaming index }
    | Index_proved found -> Index_proved (proof renaming found)
    | Length found -> Length (held renaming found)
    | Sqrt argument -> Sqrt (expr renaming argument)
    | To_f64 argument -> To_f64 (expr renaming argument)
    | Widened { argument; wider } -> Widened { argument = expr renaming argument; wider }
    | Rounded_to_i64 { argument; rounding } -> Rounded_to_i64 { argument = expr renaming argument; rounding }
    | Negate negated -> Negate (arithmetic renaming negated)
    | Chosen { condition = tested; chosen; otherwise } ->
        Chosen { condition = condition renaming tested; chosen = expr renaming chosen; otherwise = expr renaming otherwise }

  and argument renaming = function
    | Scalar_argument { parameter; value } -> Scalar_argument { parameter; value = expr renaming value }
    | Array_argument { parameter; array } -> Array_argument { parameter; array = array_expr renaming array }

  and array_expr : type k. renaming -> k array_expr -> k array_expr =
   fun renaming -> function
    | Held found -> Held (held renaming found)
    | Choose_held { condition = tested; chosen; otherwise } ->
        Choose_held { condition = condition renaming tested; chosen = array_expr renaming chosen; otherwise = array_expr renaming otherwise }

  and arithmetic : type k. renaming -> k arithmetic -> k arithmetic =
   fun renaming -> function
    | Operand o -> Operand (operand renaming o)
    | Binary (operator, left, right) -> Binary (operator, arithmetic renaming left, arithmetic renaming right)

  and expr : type k. renaming -> k expr -> k expr =
   fun renaming -> function
    | Arithmetic s -> Arithmetic (arithmetic renaming s)
    | Choose { condition = tested; chosen; otherwise } ->
        Choose { condition = condition renaming tested; chosen = expr renaming chosen; otherwise = expr renaming otherwise }

  and comparison renaming = function
    | Compare (relation, left, right) -> Compare (relation, arithmetic renaming left, arithmetic renaming right)

  and condition renaming = function
    | Compared compared -> Compared (comparison renaming compared)
    | And (left, right) -> And (condition renaming left, condition renaming right)
    | Or (left, right) -> Or (condition renaming left, condition renaming right)
    | Not negated -> Not (condition renaming negated)

  let stored renaming = function Store { local; init } -> Store { local = renamed_local renaming local; init = expr renaming init }

  let rec step : type j k. renaming -> (j -> k) -> (nothing, j) step -> (nothing, k) step =
   fun renaming jumped -> function
    | Print { ending; value } -> Print { ending; value = expr renaming value }
    | Draw_line { x1; y1; x2; y2 } -> Draw_line { x1 = expr renaming x1; y1 = expr renaming y1; x2 = expr renaming x2; y2 = expr renaming y2 }
    | Assign { local; value } -> Assign { local = Let_local.renamed renaming.local local; value = expr renaming value }
    | Assign_index { held = found; index; value } ->
        Assign_index { held = held renaming found; index = arithmetic renaming index; value = expr renaming value }
    | Assign_proved { proof = found; value } -> Assign_proved { proof = proof renaming found; value = expr renaming value }
    | Push { held = found; value } -> Push { held = held renaming found; value = expr renaming value }
    | Expect { at; relation; actual; expected } -> Expect { at; relation; actual = arithmetic renaming actual; expected = arithmetic renaming expected }
    | If { condition = tested; chosen; otherwise } ->
        If
          {
            condition = condition renaming tested;
            chosen = List.map (statement renaming jumped) chosen;
            otherwise = List.map (statement renaming jumped) otherwise;
          }
    | Run { func; arguments } -> Run { func; arguments = List.map (argument renaming) arguments }
    | Return _ -> .
    | Loop_jump jump -> Loop_jump (jumped jump)
    | Loop (While { condition = tested; body }) -> Loop (While { condition = condition renaming tested; body = List.map (looped renaming Fun.id) body })
    | Loop (Range { counter; limit; lo; hi; body; lengths = _; guard = _ }) ->
        let counter = renamed_local renaming counter and lo = arithmetic renaming lo and hi = arithmetic renaming hi in
        Loop
          (range_with_lengths_and_guard never ~counter ~limit:(renamed_local renaming limit) ~lo ~hi (proof_of counter lo hi)
             (List.map (looped renaming Fun.id) body))

  and looped : type j k. renaming -> (j -> k) -> (nothing, j) looped -> (nothing, k) looped =
   fun renaming jumped -> function Bind_each store -> Bind_each (stored renaming store) | Each s -> Each (step renaming jumped s)

  and statement : type j k. renaming -> (j -> k) -> (nothing, j) statement -> (nothing, k) statement =
   fun renaming jumped -> function Bind store -> Bind (stored renaming store) | Step s -> Step (step renaming jumped s)

  let walk renaming body = List.map (statement renaming never) body
end

type _ returned = Returns_value : 'k expr -> 'k scalar returned | Returns_nothing : unit returned
type 'g callee = { statements : (nothing, nothing) statement list; returned : 'g returned }
type inlinable = Inlinable : 'g Func.t * 'g callee -> inlinable
type inlining = { callees : inlinable list }

let callee_of : type g. inlining -> g Func.t -> g callee option =
 fun inlining func ->
  let found (Inlinable (id, callee)) : g callee option = match Func.same id func with Some Same -> Some callee | None -> None in
  List.find_map found inlining.callees

let with_result_stored parameter_count statements gives =
  let result = Local.make (parameter_count + binds statements) (expr_scalar gives) Const in
  (statements @ [ Bind (Store { local = result; init = gives }) ], result)

let callee_body : type g. int -> g callee -> (nothing, nothing) statement list =
 fun parameter_count { statements; returned } ->
  match returned with
  | Returns_value gives -> fst (with_result_stored parameter_count statements gives)
  | Returns_nothing -> statements

type 'a found =
  | Clear
  | Blocked
  | Calls : {
      statements : (nothing, nothing) statement list;
      gives : 'k expr;
      arguments : argument list;
      arrays : held_argument list;
      rebuilt : 'k operand -> 'a;
    }
      -> 'a found
  | Runs of { callee : unit callee; arguments : argument list; arrays : held_argument list }

let found_map : type a b. (a -> b) -> a found -> b found =
 fun rebuild -> function
  | Clear -> Clear
  | Blocked -> Blocked
  | Calls { statements; gives; arguments; arrays; rebuilt } -> Calls { statements; gives; arguments; arrays; rebuilt = (fun o -> rebuild (rebuilt o)) }
  | Runs { callee; arguments; arrays } -> Runs { callee; arguments; arrays }

let first_found searches =
  List.fold_left (fun found search -> match found with Clear -> search () | Blocked | Calls _ | Runs _ -> found) Clear searches

let clear_as_blocked = function Clear -> Blocked | (Blocked | Calls _ | Runs _) as found -> found

module Walk_statement_to_find_the_call_it_does_first = struct
  let rec operand : type k. inlining -> k operand -> k operand found =
   fun inlining o ->
    match o with
    | Constant _ | F64_constant _ | Read _ | Read_global _ -> Clear
    | Index_proved _ | Length _ | Chosen _ -> Blocked
    | Call { func; arguments } -> (
        let not_inlined () = clear_as_blocked (found_map (fun arguments -> Call { func; arguments }) (argument_list inlining arguments)) in
        match (callee_of inlining func, held_arguments arguments) with
        | Some { statements; returned = Returns_value gives }, Some arrays -> Calls { statements; gives; arguments; arrays; rebuilt = (fun o -> o) }
        | Some { statements = _; returned = Returns_value _ }, None | None, (Some _ | None) -> not_inlined ())
    | Index { held; index } -> clear_as_blocked (found_map (fun index -> Index { held; index }) (arithmetic inlining index))
    | Sqrt argument -> clear_as_blocked (found_map (fun argument -> Sqrt argument) (expr inlining argument))
    | To_f64 argument -> clear_as_blocked (found_map (fun argument -> To_f64 argument) (expr inlining argument))
    | Widened { argument; wider } -> clear_as_blocked (found_map (fun argument -> Widened { argument; wider }) (expr inlining argument))
    | Rounded_to_i64 { argument; rounding } ->
        clear_as_blocked (found_map (fun argument -> Rounded_to_i64 { argument; rounding }) (expr inlining argument))
    | Negate negated -> clear_as_blocked (found_map (fun negated -> Negate negated) (arithmetic inlining negated))

  and argument_list inlining arguments =
    first_found
      (List.mapi
         (fun position found () ->
           found_map (fun found -> List.mapi (fun other unchanged -> if other = position then found else unchanged) arguments) (argument inlining found))
         arguments)

  and argument inlining = function
    | Scalar_argument { parameter; value } -> found_map (fun value -> Scalar_argument { parameter; value }) (expr inlining value)
    | Array_argument { parameter; array } -> found_map (fun array -> Array_argument { parameter; array }) (array_expr array)

  and array_expr : type k. k array_expr -> k array_expr found = function Held _ -> Clear | Choose_held _ -> Blocked

  and arithmetic : type k. inlining -> k arithmetic -> k arithmetic found =
   fun inlining -> function
    | Operand o -> found_map (fun o -> Operand o) (operand inlining o)
    | Binary (operator, left, right) ->
        clear_as_blocked
          (first_found
             [ (fun () -> found_map (fun left -> Binary (operator, left, right)) (arithmetic inlining left));
               (fun () -> found_map (fun right -> Binary (operator, left, right)) (arithmetic inlining right)) ])

  and expr : type k. inlining -> k expr -> k expr found =
   fun inlining -> function
    | Arithmetic s -> found_map (fun s -> Arithmetic s) (arithmetic inlining s)
    | Choose _ -> Blocked

  and comparison inlining = function
    | Compare (relation, left, right) ->
        clear_as_blocked
          (first_found
             [ (fun () -> found_map (fun left -> Compare (relation, left, right)) (arithmetic inlining left));
               (fun () -> found_map (fun right -> Compare (relation, left, right)) (arithmetic inlining right)) ])

  and condition inlining = function
    | Compared compared -> found_map (fun compared -> Compared compared) (comparison inlining compared)
    | Not negated -> found_map (fun negated -> Not negated) (condition inlining negated)
    | And _ | Or _ -> Blocked

  let step inlining : (nothing, 'j) step -> (nothing, 'j) step found = function
    | Print { ending; value } -> found_map (fun value -> Print { ending; value }) (expr inlining value)
    | Draw_line { x1; y1; x2; y2 } ->
        first_found
          [ (fun () -> found_map (fun x1 -> Draw_line { x1; y1; x2; y2 }) (expr inlining x1));
            (fun () -> found_map (fun y1 -> Draw_line { x1; y1; x2; y2 }) (expr inlining y1));
            (fun () -> found_map (fun x2 -> Draw_line { x1; y1; x2; y2 }) (expr inlining x2));
            (fun () -> found_map (fun y2 -> Draw_line { x1; y1; x2; y2 }) (expr inlining y2)) ]
    | Assign { local; value } -> found_map (fun value -> Assign { local; value }) (expr inlining value)
    | Assign_index { held; index; value } ->
        first_found
          [ (fun () -> found_map (fun index -> Assign_index { held; index; value }) (arithmetic inlining index));
            (fun () -> found_map (fun value -> Assign_index { held; index; value }) (expr inlining value)) ]
    | Assign_proved { proof; value } -> found_map (fun value -> Assign_proved { proof; value }) (expr inlining value)
    | Push { held; value } -> found_map (fun value -> Push { held; value }) (expr inlining value)
    | Expect { at; relation; actual; expected } ->
        first_found
          [ (fun () -> found_map (fun actual -> Expect { at; relation; actual; expected }) (arithmetic inlining actual));
            (fun () -> found_map (fun expected -> Expect { at; relation; actual; expected }) (arithmetic inlining expected)) ]
    | If { condition = tested; chosen; otherwise } -> found_map (fun tested -> If { condition = tested; chosen; otherwise }) (condition inlining tested)
    | Run { func; arguments } -> (
        match (callee_of inlining func, held_arguments arguments) with
        | Some callee, Some arrays -> Runs { callee; arguments; arrays }
        | Some _, None | None, (Some _ | None) -> found_map (fun arguments -> Run { func; arguments }) (argument_list inlining arguments))
    | Return _ -> .
    | Loop_jump _ -> Clear
    | Loop (While _) -> Blocked
    | Loop (Range { counter; limit; lo; hi; body; lengths; guard }) ->
        first_found
          [ (fun () -> found_map (fun lo -> Loop (Range { counter; limit; lo; hi; body; lengths; guard })) (arithmetic inlining lo));
            (fun () -> found_map (fun hi -> Loop (Range { counter; limit; lo; hi; body; lengths; guard })) (arithmetic inlining hi)) ]

  let statement inlining = function
    | Bind (Store { local; init }) -> found_map (fun init -> Bind (Store { local; init })) (expr inlining init)
    | Step s -> found_map (fun s -> Step s) (step inlining s)

  let walk = statement
end

type 'a rewritten = Unchanged | Rewritten of 'a

let kept original = function Unchanged -> original | Rewritten found -> found

let rec statements_hold_a_loop statements = List.exists statement_holds_a_loop statements

and statement_holds_a_loop = function Bind _ -> false | Step s -> step_holds_a_loop s

and step_holds_a_loop = function
  | Loop _ -> true
  | If { condition = _; chosen; otherwise } -> statements_hold_a_loop chosen || statements_hold_a_loop otherwise
  | Print _ | Draw_line _ | Assign _ | Assign_index _ | Assign_proved _ | Push _ | Expect _ | Run _ | Return _ | Loop_jump _ -> false

let with_callee_if_inlinable calls inlining f =
  let index = function_index f in
  let inlinable =
    match f with
    | Valued { id; body = Valued_returns_at_end { statements; gives } } -> Some (Inlinable (id, { statements; returned = Returns_value gives }))
    | Void { id; body = Void_returns_at_end statements } -> Some (Inlinable (id, { statements; returned = Returns_nothing }))
    | Valued { id = _; body = Valued_returns_anywhere _ } | Void { id = _; body = Void_returns_anywhere _ } -> None
  in
  match inlinable with
  | Some (Inlinable (_, callee) as found) when (not (List.exists (calls_itself calls) (reached calls [ index ]))) && not (statements_hold_a_loop callee.statements) ->
      if
        Walk_block_to_count_the_operations_it_does.walk (callee_body (List.length (function_parameters f)) callee) <= most_operations_inlined
      then { callees = found :: inlining.callees }
      else inlining
  | Some (Inlinable _) | None -> inlining

module Walk_program_to_inline_each_call_the_rules_allow = struct

  let rec looped : inlining -> int -> (nothing, jump) looped list -> (nothing, jump) looped list rewritten * int =
   fun inlining next body ->
    let statements, next = block inlining next (List.map statement_of body) in
    ((match statements with Unchanged -> Unchanged | Rewritten statements -> Rewritten (List.map looped_of statements)), next)

  and statement : type j. inlining -> int -> (nothing, j) statement -> (nothing, j) statement list rewritten * int =
   fun inlining next found ->
    match Walk_statement_to_find_the_call_it_does_first.walk inlining found with
    | Runs { callee; arguments; arrays } ->
        let frame = callers_frame next arguments in
        let renaming = renaming_into frame arrays in
        let inlined, next = body_inlined inlining frame arguments renaming (callee_body (List.length arguments) callee) in
        (Rewritten inlined, next)
    | Calls { statements; gives; arguments; arrays; rebuilt } ->
        let frame = callers_frame next arguments in
        let body, result = with_result_stored (List.length arguments) statements gives in
        let renaming = renaming_into frame arrays in
        let inlined, next = body_inlined inlining frame arguments renaming body in
        let after = rebuilt (Read (renaming.local result)) in
        let rest, next = statement inlining next after in
        (Rewritten (inlined @ kept [ after ] rest), next)
    | Clear | Blocked -> descended inlining next found

  and descended : type j. inlining -> int -> (nothing, j) statement -> (nothing, j) statement list rewritten * int =
   fun inlining next -> function
    | Step (If { condition; chosen; otherwise }) -> (
        let chosen_now, next = block inlining next chosen in
        let otherwise_now, next = block inlining next otherwise in
        match (chosen_now, otherwise_now) with
        | Unchanged, Unchanged -> (Unchanged, next)
        | Rewritten _, (Unchanged | Rewritten _) | Unchanged, Rewritten _ ->
            (Rewritten [ Step (If { condition; chosen = kept chosen chosen_now; otherwise = kept otherwise otherwise_now }) ], next))
    | Step (Loop (While { condition; body })) -> (
        match looped inlining next body with
        | Unchanged, next -> (Unchanged, next)
        | Rewritten body, next -> (Rewritten [ Step (Loop (While { condition; body })) ], next))
    | Step (Loop (Range { counter; limit; lo; hi; body; lengths = _; guard = _ })) -> (
        match looped inlining next body with
        | Unchanged, next -> (Unchanged, next)
        | Rewritten body, next -> (Rewritten [ Step (Loop (range_with_lengths_and_guard never ~counter ~limit ~lo ~hi (proof_of counter lo hi) body)) ], next))
    | Bind _ | Step (Print _ | Draw_line _ | Assign _ | Assign_index _ | Assign_proved _ | Push _ | Expect _ | Run _ | Return _ | Loop_jump _) -> (Unchanged, next)

  and block : type j. inlining -> int -> (nothing, j) statement list -> (nothing, j) statement list rewritten * int =
   fun inlining next statements ->
    let results, next =
      List.fold_left
        (fun (results, next) found ->
          let result, next = statement inlining next found in
          (results @ [ (found, result) ], next))
        ([], next) statements
    in
    if List.for_all (function _, Unchanged -> true | _, Rewritten _ -> false) results then (Unchanged, next)
    else (Rewritten (List.concat_map (fun (found, result) -> kept [ found ] result) results), next)

  and body_inlined : type j. inlining -> callers_frame -> argument list -> renaming -> (nothing, nothing) statement list -> (nothing, j) statement list * int =
   fun inlining frame arguments renaming body ->
    let renamed = Walk_callee_body_to_renumber_its_locals_into_the_callers_frame_and_swap_its_array_parameters_for_the_arguments.walk renaming body in
    let bound =
      List.filter_map
        (function
          | Scalar_argument { parameter; value } -> Some (Bind (Store { local = renaming.local parameter; init = value }))
          | Array_argument _ -> None)
        arguments
    in
    let inlined, next = block inlining (frame.first_free + binds body) bound in
    (kept bound inlined @ renamed, next)

  let func inlining f =
    match f with
    | Valued { id; body = Valued_returns_at_end { statements; gives } } -> (
        let given = Local.make (function_locals f) (expr_scalar gives) Const in
        match block inlining (function_locals f + 1) (statements @ [ Bind (Store { local = given; init = gives }) ]) with
        | Unchanged, _ -> f
        | Rewritten statements, _ -> Valued { id; body = Valued_returns_at_end { statements; gives = Arithmetic (Operand (Read given)) } })
    | Void { id; body = Void_returns_at_end statements } -> (
        match block inlining (function_locals f) statements with
        | Unchanged, _ -> f
        | Rewritten statements, _ -> Void { id; body = Void_returns_at_end statements })
    | Valued { id = _; body = Valued_returns_anywhere _ } | Void { id = _; body = Void_returns_anywhere _ } -> f

  let top inlining (tops, next) = function
    | Statement s ->
        let statements, next = statement inlining next s in
        (tops @ List.map (fun s -> Statement s) (kept [ s ] statements), next)
    | (Set_global _ | Set_array_global _) as global -> (tops @ [ global ], next)

  let walk calls ({ functions; main } as program : checked) =
    let below = below_recursion calls in
    let inlining, functions =
      List.fold_left
        (fun (inlining, done_) f ->
          let f = if List.mem (function_index f) below then f else func inlining f in
          (with_callee_if_inlinable calls inlining f, done_ @ [ f ]))
        ({ callees = [] }, []) functions
    in
    let main, _ = List.fold_left (top inlining) ([], main_locals program) main in
    { functions; main }
end

module Walk_program_to_read_each_global_bound_to_a_literal_as_that_literal = struct
  type literal = Literal : 'k Global.t * 'k operand -> literal

  let read_as_literal : type k. literal list -> k Global.t -> k operand -> k operand =
   fun literals global o ->
    match List.find_opt (fun (Literal (bound, _)) -> Global.index bound = Global.index global) literals with
    | Some (Literal (bound, literal)) -> ( match same_scalar (Global.scalar bound) (Global.scalar global) with Some Same -> literal | None -> o)
    | None -> o

  let rec operand : type k. literal list -> k operand -> k operand =
   fun literals o ->
    match o with
    | Constant _ | F64_constant _ | Read _ | Index_proved _ | Length _ -> o
    | Read_global global -> read_as_literal literals global o
    | Call { func; arguments } -> Call { func; arguments = List.map (argument literals) arguments }
    | Index { held; index } -> Index { held; index = arithmetic literals index }
    | Sqrt e -> Sqrt (expr literals e)
    | To_f64 e -> To_f64 (expr literals e)
    | Widened { argument; wider } -> Widened { argument = expr literals argument; wider }
    | Rounded_to_i64 { argument; rounding } -> Rounded_to_i64 { argument = expr literals argument; rounding }
    | Negate negated -> Negate (arithmetic literals negated)
    | Chosen { condition = tested; chosen; otherwise } ->
        Chosen { condition = condition literals tested; chosen = expr literals chosen; otherwise = expr literals otherwise }

  and argument literals = function
    | Scalar_argument { parameter; value } -> Scalar_argument { parameter; value = expr literals value }
    | Array_argument { parameter; array } -> Array_argument { parameter; array = array_expr literals array }

  and array_expr : type k. literal list -> k array_expr -> k array_expr =
   fun literals -> function
    | Held _ as held -> held
    | Choose_held { condition = tested; chosen; otherwise } ->
        Choose_held { condition = condition literals tested; chosen = array_expr literals chosen; otherwise = array_expr literals otherwise }

  and arithmetic : type k. literal list -> k arithmetic -> k arithmetic =
   fun literals -> function
    | Operand o -> Operand (operand literals o)
    | Binary (operator, left, right) -> Binary (operator, arithmetic literals left, arithmetic literals right)

  and expr : type k. literal list -> k expr -> k expr =
   fun literals -> function
    | Arithmetic a -> Arithmetic (arithmetic literals a)
    | Choose { condition = tested; chosen; otherwise } ->
        Choose { condition = condition literals tested; chosen = expr literals chosen; otherwise = expr literals otherwise }

  and comparison literals = function Compare (relation, left, right) -> Compare (relation, arithmetic literals left, arithmetic literals right)

  and condition literals = function
    | Compared compared -> Compared (comparison literals compared)
    | And (left, right) -> And (condition literals left, condition literals right)
    | Or (left, right) -> Or (condition literals left, condition literals right)
    | Not negated -> Not (condition literals negated)

  let stored literals = function Store { local; init } -> Store { local; init = expr literals init }

  let rec step : type r j. literal list -> (r -> r) -> (r, j) step -> (r, j) step =
   fun literals returned -> function
    | Print { ending; value } -> Print { ending; value = expr literals value }
    | Draw_line { x1; y1; x2; y2 } -> Draw_line { x1 = expr literals x1; y1 = expr literals y1; x2 = expr literals x2; y2 = expr literals y2 }
    | Assign { local; value } -> Assign { local; value = expr literals value }
    | Assign_index { held; index; value } -> Assign_index { held; index = arithmetic literals index; value = expr literals value }
    | Assign_proved { proof; value } -> Assign_proved { proof; value = expr literals value }
    | Push { held; value } -> Push { held; value = expr literals value }
    | Expect { at; relation; actual; expected } -> Expect { at; relation; actual = arithmetic literals actual; expected = arithmetic literals expected }
    | If { condition = tested; chosen; otherwise } ->
        If
          {
            condition = condition literals tested;
            chosen = List.map (statement literals returned) chosen;
            otherwise = List.map (statement literals returned) otherwise;
          }
    | Run { func; arguments } -> Run { func; arguments = List.map (argument literals) arguments }
    | Return r -> Return (returned r)
    | Loop_jump _ as jumped -> jumped
    | Loop (While { condition = tested; body }) -> Loop (While { condition = condition literals tested; body = List.map (looped literals returned) body })
    | Loop (Range { counter; limit; lo; hi; body; lengths; guard }) ->
        Loop (Range { counter; limit; lo = arithmetic literals lo; hi = arithmetic literals hi; body = List.map (looped literals returned) body; lengths; guard })

  and looped : type r j. literal list -> (r -> r) -> (r, j) looped -> (r, j) looped =
   fun literals returned -> function Bind_each store -> Bind_each (stored literals store) | Each s -> Each (step literals returned s)

  and statement : type r j. literal list -> (r -> r) -> (r, j) statement -> (r, j) statement =
   fun literals returned -> function Bind store -> Bind (stored literals store) | Step s -> Step (step literals returned s)

  let top literals = function
    | Set_global { global; init } -> Set_global { global; init = expr literals init }
    | Set_array_global { global; elements } -> Set_array_global { global; elements = List.map (expr literals) elements }
    | Statement s -> Statement (statement literals never s)

  let rec mapped_block literals { earlier; last } =
    let earlier = List.map (statement literals (expr literals)) earlier in
    match last with
    | Ends_with_return value -> { earlier; last = Ends_with_return (expr literals value) }
    | Ends_with_if { condition = tested; chosen; otherwise } ->
        { earlier; last = Ends_with_if { condition = condition literals tested; chosen = mapped_block literals chosen; otherwise = mapped_block literals otherwise } }

  let func literals = function
    | Valued { id; body = Valued_returns_anywhere block } -> Valued { id; body = Valued_returns_anywhere (mapped_block literals block) }
    | Valued { id; body = Valued_returns_at_end { statements; gives } } ->
        Valued { id; body = Valued_returns_at_end { statements = List.map (statement literals never) statements; gives = expr literals gives } }
    | Void { id; body = Void_returns_anywhere statements } -> Void { id; body = Void_returns_anywhere (List.map (statement literals Fun.id) statements) }
    | Void { id; body = Void_returns_at_end statements } -> Void { id; body = Void_returns_at_end (List.map (statement literals never) statements) }

  let bound_in_order (literals, tops) found =
    let found = top literals found in
    match found with
    | Set_global { global; init } -> (
        match as_literal init with Some literal -> (Literal (global, literal) :: literals, tops @ [ found ]) | None -> (literals, tops @ [ found ]))
    | Set_array_global _ | Statement _ -> (literals, tops @ [ found ])

  let walk ({ functions; main } : checked) =
    let literals, main = List.fold_left bound_in_order ([], []) main in
    { functions = List.map (func literals) functions; main }
end

module Inlined : sig
  type t

  val make : int list -> checked -> t
  val program : t -> checked
  val number : t -> 'g Func.t -> int
end = struct
  type t = { kept : int list; program : checked }

  let make kept program = { kept; program }
  let program { kept = _; program } = program

  let number { kept; program = _ } func =
    let rec position at = function
      | [] -> invalid_arg "Check: a call to a function the program does not keep"
      | index :: rest -> if index = Func.index func then at else position (at + 1) rest
    in
    position 0 kept
end

let inlined checked =
  let program = Walk_program_to_inline_each_call_the_rules_allow.walk (Walk_program_to_list_the_functions_called_by_main_and_by_each_function.walk checked) checked in
  let calls = Walk_program_to_list_the_functions_called_by_main_and_by_each_function.walk program in
  let kept = List.sort compare (reached calls calls.from_main) in
  let program = { program with functions = List.filter (fun f -> List.mem (function_index f) kept) program.functions } in
  Inlined.make kept (Walk_program_to_read_each_global_bound_to_a_literal_as_that_literal.walk program)
