type operation = Add of Vocabulary.some_scalar | Subtract of Vocabulary.some_scalar | Multiply of Vocabulary.some_scalar | Divide of Vocabulary.some_scalar | Remainder of Vocabulary.integer

type comparison = { number : Vocabulary.some_scalar; relation : Vocabulary.relation; left : number; right : number }

and test = Compared of comparison | And of test * test | Or of test * test | Not of test

and number =
  | Constant of Int64.t
  | Load of int
  | Load_global of int
  | Index of { array : held; index : number }
  | Length of held
  | Binary of { operation : operation; left : number; right : number }
  | Sqrt of number
  | To_f64 of { integer : Vocabulary.integer; argument : number }
  | Round_to_i64 of { rounding : Vocabulary.rounding; argument : number }
  | Negate of { number : Vocabulary.some_scalar; argument : number }
  | Call of { func : int; arguments : argument list }
  | Chosen of { test : test; chosen : number; otherwise : number }

and held = Parameter of int | Global_array of int | Chosen_array of { test : test; chosen : held; otherwise : held }
and argument = Number_argument of number | Array_argument of held

type ('r, 'j) statement =
  | Store of { slot : int; value : number }
  | Store_global of { global : int; value : number }
  | New_array of { index : int; number : Vocabulary.some_scalar; elements : number list }
  | Store_index of { array : held; index : number; value : number }
  | Push of { array : held; value : number }
  | Fail_unless_same_length of { now : number; recorded : number }
  | Print of { number : Vocabulary.some_scalar; ending : Vocabulary.ending; value : number }
  | Line of { x1 : number; y1 : number; x2 : number; y2 : number }
  | Run of { func : int; arguments : argument list }
  | Expect of { number : Vocabulary.some_scalar; relation : Vocabulary.relation; at : Vocabulary.position; actual : number; expected : number }
  | If of { test : test; chosen : ('r, 'j) statement list; otherwise : ('r, 'j) statement list }
  | While of { checks : ('r, Vocabulary.nothing) statement list; test : test; body : ('r, Vocabulary.jump) statement list }
  | Return of 'r
  | Loop_jump of 'j

type ending = Returns of number | Branches of { test : test; chosen : valued_block; otherwise : valued_block }
and valued_block = { statements : (number, Vocabulary.nothing) statement list; ending : ending }

type kind = Number_parameter | Array_parameter
type valued_function = Valued_function of { parameters : kind list; slots : int; block : valued_block }
type void_function = Void_function of { parameters : kind list; slots : int; statements : (unit, Vocabulary.nothing) statement list }

type code = {
  valued : valued_function list;
  void : void_function list;
  main_slots : int;
  main : (Vocabulary.nothing, Vocabulary.nothing) statement list;
  globals : int;
  arrays : int;
}
type undecodable = { at_byte : int }
type piece = Printed of string | Drew of { x1 : Int64.t; y1 : Int64.t; x2 : Int64.t; y2 : Int64.t }
type outcome = Finished | Trapped of Vocabulary.trap | Failed of string | Broken of string

let piece_text = function
  | Printed text -> text
  | Drew { x1; y1; x2; y2 } -> Vocabulary.line_start ^ String.concat Vocabulary.line_between (List.map Vocabulary.f64_text [ x1; y1; x2; y2 ]) ^ "\n"

let merged pieces =
  List.rev
    (List.fold_left
       (fun found piece ->
         match (piece, found) with
         | Printed text, Printed earlier :: rest -> Printed (earlier ^ text) :: rest
         | (Printed _ | Drew _), _ -> piece :: found)
       [] pieces)

let slot local = Check.Frame_slot.index (Check.Local.frame_slot local)

let type_byte = function
  | Vocabulary.U8 -> '\000'
  | Vocabulary.U32 -> '\001'
  | Vocabulary.I32 -> '\002'
  | Vocabulary.U64 -> '\003'
  | Vocabulary.I64 -> '\004'

let byte_type byte = List.find_opt (fun integer -> type_byte integer = byte) Vocabulary.integers
let number_byte = function Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer) -> type_byte integer | Vocabulary.Some_scalar Vocabulary.F64_scalar -> '\005'
let numbers = List.map (fun integer -> Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer)) Vocabulary.integers @ [ Vocabulary.Some_scalar Vocabulary.F64_scalar ]
let byte_number byte = List.find_opt (fun number -> number_byte number = byte) numbers

let relation_byte = function
  | Vocabulary.Less -> '\000'
  | Vocabulary.Less_equal -> '\001'
  | Vocabulary.Greater -> '\002'
  | Vocabulary.Greater_equal -> '\003'
  | Vocabulary.Equal -> '\004'
  | Vocabulary.Not_equal -> '\005'

let byte_relation byte = List.find_opt (fun relation -> relation_byte relation = byte) Vocabulary.relations

let ending_byte = function Vocabulary.Newline -> '\000' | Vocabulary.Same_line -> '\001'
let byte_ending byte = List.find_opt (fun ending -> ending_byte ending = byte) Vocabulary.endings
let rounding_byte = function Vocabulary.Ties_to_even -> '\000' | Vocabulary.Toward_zero -> '\001'
let byte_rounding byte = List.find_opt (fun rounding -> rounding_byte rounding = byte) Vocabulary.roundings



let rec each f = function
  | [] -> []
  | item :: rest ->
      let found = f item in
      found :: each f rest

let operation_of : type k. k Vocabulary.operator -> k Vocabulary.scalar -> operation =
 fun operator scalar ->
  match operator with
  | Vocabulary.Add -> Add (Vocabulary.Some_scalar scalar)
  | Vocabulary.Subtract -> Subtract (Vocabulary.Some_scalar scalar)
  | Vocabulary.Multiply -> Multiply (Vocabulary.Some_scalar scalar)
  | Vocabulary.Divide -> Divide (Vocabulary.Some_scalar scalar)
  | Vocabulary.Remainder -> ( match scalar with Vocabulary.Integer_scalar integer -> Remainder integer)

let kind = function Check.Scalar_parameter _ -> Number_parameter | Check.Array_parameter _ -> Array_parameter

let lower ({ Check.functions; main } as checked) : code =
  let _, _, place =
    List.fold_left
      (fun (valued, void, place) f ->
        match f with
        | Check.Valued _ -> (valued + 1, void, place @ [ valued ])
        | Check.Void _ -> (valued, void + 1, place @ [ void ]))
      (0, 0, []) functions
  in
  let place = Array.of_list place in
  let reference = function
    | Check.Local_held local -> Parameter (Check.Frame_slot.index (Check.Array_local.frame_slot local))
    | Check.Global_held global -> Global_array (Check.Array_global.index global)
   in

  let rec operand : type k. k Check.operand -> number = function
    | Check.Constant value -> Constant (Vocabulary.value_bits value)
    | Check.F64_constant f -> Constant (Vocabulary.F64.bits f)
    | Check.To_f64 argument -> ( match Check.expr_scalar argument with Vocabulary.Integer_scalar integer -> To_f64 { integer; argument = expr argument })
    | Check.Widened { argument; wider = _ } -> expr argument
    | Check.Rounded_to_i64 { argument; rounding } -> Round_to_i64 { rounding; argument = expr argument }
    | Check.Negate negated -> Negate { number = Vocabulary.Some_scalar (Check.arithmetic_scalar negated); argument = arithmetic negated }
    | Check.Sqrt argument -> Sqrt (expr argument)
    | Check.Read local -> Load (slot local)
    | Check.Read_global global -> Load_global (Check.Global.index global)
    | Check.Call { func; arguments } -> Call { func = place.(Check.Func.index func); arguments = List.map argument arguments }
    | Check.Index { held; index } -> Index { array = reference held; index = arithmetic index }
    | Check.Index_proved proof -> Index { array = reference (Check.Proof.held proof); index = Load (slot (Check.Proof.counter proof)) }
    | Check.Length held -> Length (reference held)
    | Check.Chosen { condition; chosen; otherwise } -> Chosen { test = test condition; chosen = expr chosen; otherwise = expr otherwise }
  
  and argument = function
    | Check.Scalar_argument { parameter = _; value } -> Number_argument (expr value)
    | Check.Array_argument { parameter = _; array } -> Array_argument (array_expr array)
  
  and array_expr : type k. k Check.array_expr -> held = function
    | Check.Held held -> reference held
    | Check.Choose_held { condition; chosen; otherwise } -> Chosen_array { test = test condition; chosen = array_expr chosen; otherwise = array_expr otherwise }
  
  and arithmetic : type k. k Check.arithmetic -> number = function
    | Check.Operand o -> operand o
    | Check.Binary (operator, left, right) -> Binary { operation = operation_of operator (Check.arithmetic_scalar left); left = arithmetic left; right = arithmetic right }
  
  and expr : type k. k Check.expr -> number = function
    | Check.Arithmetic s -> arithmetic s
    | Check.Choose { condition; chosen; otherwise } -> Chosen { test = test condition; chosen = expr chosen; otherwise = expr otherwise }
  
  and test = function
    | Check.Compared compared -> Compared (comparison compared)
    | Check.And (left, right) -> And (test left, test right)
    | Check.Or (left, right) -> Or (test left, test right)
    | Check.Not negated -> Not (test negated)

  and comparison = function
    | Check.Compare (relation, left, right) -> { number = Vocabulary.Some_scalar (Check.arithmetic_scalar left); relation; left = arithmetic left; right = arithmetic right }
   in

  let store local value = Store { slot = slot local; value = expr value } in

  let initialized (Check.Store { local; init }) = store local init
   in

  let rec step : type a r j. int -> Check.some_held list -> (a -> r) -> (j -> (r, j) statement list) -> (a, j) Check.step -> (r, j) statement list =
   fun base enclosing returning jumped -> function
    | Check.If { condition; chosen; otherwise } ->
        [ If { test = test condition; chosen = List.concat_map (statement base enclosing returning jumped) chosen; otherwise = List.concat_map (statement base enclosing returning jumped) otherwise } ]
    | Check.Print { ending; value } -> [ Print { number = Vocabulary.Some_scalar (Check.expr_scalar value); ending; value = expr value } ]
    | Check.Draw_line { x1; y1; x2; y2 } -> [ Line { x1 = expr x1; y1 = expr y1; x2 = expr x2; y2 = expr y2 } ]
    | Check.Assign { local; value } -> [ store (Check.Let_local.local local) value ]
    | Check.Assign_index { held; index; value } -> [ Store_index { array = reference held; index = arithmetic index; value = expr value } ]
    | Check.Assign_proved { proof; value } ->
        [ Store_index { array = reference (Check.Proof.held proof); index = Load (slot (Check.Proof.counter proof)); value = expr value } ]
    | Check.Push { held; value } -> [ Push { array = reference held; value = expr value } ]
    | Check.Expect { at; relation; actual; expected } ->
        [ Expect { number = Vocabulary.Some_scalar (Check.arithmetic_scalar actual); relation; at; actual = arithmetic actual; expected = arithmetic expected } ]
    | Check.Run { func; arguments } -> [ Run { func = place.(Check.Func.index func); arguments = List.map argument arguments } ]
    | Check.Return r -> [ Return (returning r) ]
    | Check.Loop_jump jump -> jumped jump
    | Check.Loop found -> loop base enclosing returning found
  
  and looped : type a r j. int -> Check.some_held list -> (a -> r) -> (j -> (r, j) statement list) -> (a, j) Check.looped -> (r, j) statement list =
   fun base enclosing returning jumped -> function
    | Check.Bind_each found -> [ initialized found ]
    | Check.Each s -> step base enclosing returning jumped s
  
  and while_loop : type a r j.
      int -> Check.some_held list -> (a -> r) -> (r, Vocabulary.nothing) statement list -> test -> (a, Vocabulary.jump) Check.looped list -> (r, Vocabulary.jump) statement list -> (r, j) statement list =
   fun base enclosing returning checks tested body stepped ->
    let jumped = function Vocabulary.Break -> [ Loop_jump Vocabulary.Break ] | Vocabulary.Continue -> stepped @ [ Loop_jump Vocabulary.Continue ] in
    [ While { checks; test = tested; body = List.concat_map (looped base enclosing returning jumped) body @ stepped } ]
  
  and loop : type a r j. int -> Check.some_held list -> (a -> r) -> a Check.loop -> (r, j) statement list =
   fun base enclosing returning -> function
    | Check.While { condition; body } -> while_loop base enclosing returning [] (test condition) body []
    | Check.Range { counter; limit; lo; hi; body; lengths; guard = _ } ->
        let recording, fixed =
          match lengths with
          | Check.Lengths_of_its_body Check.Some_length_may_change -> ([], [])
          | Check.Lengths_of_its_body (Check.Every_length_fixed indexed) -> (indexed, indexed)
          | Check.Lengths_fixed_outside -> ([], enclosing)
        in
        let recorded = List.mapi (fun k (Check.Some_held held) -> Store { slot = base + k; value = Length (reference held) }) recording in
        let checks = List.mapi (fun k (Check.Some_held held) -> Fail_unless_same_length { now = Length (reference held); recorded = Load (base + k) }) fixed in
        let range body = Check.range_loop ~counter ~limit ~lo ~hi body in
        let lowered { Check.set_counter = _; set_limit = _; condition; body; step } =
          let { Check.counter; next } = step in
          let stepped = [ store counter next ] in
          while_loop base fixed returning checks (Compared (comparison condition)) body stepped
        in
        let checked = range body in
        [ initialized checked.Check.set_counter; initialized checked.Check.set_limit ] @ recorded @ lowered checked
  
  and statement : type a r j. int -> Check.some_held list -> (a -> r) -> (j -> (r, j) statement list) -> (a, j) Check.statement -> (r, j) statement list =
   fun base enclosing returning jumped -> function
    | Check.Bind found -> [ initialized found ]
    | Check.Step s -> step base enclosing returning jumped s
   in

  let rec valued_block base { Check.earlier; last } =
    let statements = List.concat_map (statement base [] expr Vocabulary.never) earlier in
    match last with
    | Check.Ends_with_return value -> { statements; ending = Returns (expr value) }
    | Check.Ends_with_if { condition; chosen; otherwise } ->
        { statements; ending = Branches { test = test condition; chosen = valued_block base chosen; otherwise = valued_block base otherwise } }
   in

  let top base = function
    | Check.Set_global { global; init } -> [ Store_global { global = Check.Global.index global; value = expr init } ]
    | Check.Set_array_global { global; elements } -> [ New_array { index = Check.Array_global.index global; number = Vocabulary.Some_scalar (Check.held_scalar (Check.Global_held global)); elements = List.map expr elements } ]
    | Check.Statement s -> statement base [] Vocabulary.never Vocabulary.never s in
  let header f =
    let parameters = List.map kind (Check.function_parameters f) in
    let base = Check.function_locals f in
    (parameters, base, base + Check.function_most_indexed f)
  in
  let valued_of f =
    let parameters, base, slots = header f in
    match f with
    | Check.Valued { id = _; body = Check.Valued_returns_anywhere returning } -> [ Valued_function { parameters; slots; block = valued_block base returning } ]
    | Check.Valued { id = _; body = Check.Valued_returns_at_end { statements; gives } } ->
        [ Valued_function { parameters; slots; block = { statements = List.concat_map (statement base [] Vocabulary.never Vocabulary.never) statements; ending = Returns (expr gives) } } ]
    | Check.Void _ -> []
  in
  let void_of f =
    let parameters, base, slots = header f in
    match f with
    | Check.Void { id = _; body = Check.Void_returns_anywhere body } -> [ Void_function { parameters; slots; statements = List.concat_map (statement base [] Fun.id Vocabulary.never) body } ]
    | Check.Void { id = _; body = Check.Void_returns_at_end body } -> [ Void_function { parameters; slots; statements = List.concat_map (statement base [] Vocabulary.never Vocabulary.never) body } ]
    | Check.Valued _ -> []
  in
  {
    valued = List.concat_map valued_of functions;
    void = List.concat_map void_of functions;
    main_slots = Check.main_locals checked + Check.main_most_indexed checked;
    main = List.concat_map (top (Check.main_locals checked)) main;
    globals = Check.main_globals checked;
    arrays = List.length (Check.main_arrays checked);
  }

type number_op =
  | Op_constant
  | Op_load
  | Op_load_global
  | Op_index
  | Op_length
  | Op_add
  | Op_subtract
  | Op_multiply
  | Op_divide
  | Op_remainder
  | Op_sqrt
  | Op_to_f64
  | Op_round_to_i64
  | Op_negate
  | Op_call
  | Op_chosen

type array_op =
  | Op_parameter
  | Op_global_array
  | Op_chosen_array

type test_op =
  | Op_and
  | Op_or
  | Op_not

type statement_op =
  | Op_store
  | Op_store_global
  | Op_new_array
  | Op_store_index
  | Op_push
  | Op_fail_unless_same_length
  | Op_print
  | Op_line
  | Op_run
  | Op_expect
  | Op_if
  | Op_while
  | Op_return
  | Op_break
  | Op_continue

type ending_op =
  | Op_returns
  | Op_branches

type opcode = Number_op of number_op | Array_op of array_op | Test_op of test_op | Statement_op of statement_op | Ending_op of ending_op

let number_op_byte = function
  | Op_constant -> '\001'
  | Op_load -> '\002'
  | Op_load_global -> '\003'
  | Op_index -> '\004'
  | Op_length -> '\005'
  | Op_add -> '\006'
  | Op_subtract -> '\007'
  | Op_multiply -> '\008'
  | Op_divide -> '\009'
  | Op_remainder -> '\010'
  | Op_sqrt -> '\011'
  | Op_to_f64 -> '\012'
  | Op_round_to_i64 -> '\013'
  | Op_negate -> '\014'
  | Op_call -> '\015'
  | Op_chosen -> '\016'

let array_op_byte = function
  | Op_parameter -> '\017'
  | Op_global_array -> '\018'
  | Op_chosen_array -> '\019'

let test_op_byte = function
  | Op_and -> '\035'
  | Op_or -> '\036'
  | Op_not -> '\037'

let statement_op_byte = function
  | Op_store -> '\020'
  | Op_store_global -> '\021'
  | Op_new_array -> '\022'
  | Op_store_index -> '\023'
  | Op_push -> '\024'
  | Op_fail_unless_same_length -> '\025'
  | Op_print -> '\026'
  | Op_line -> '\027'
  | Op_run -> '\028'
  | Op_expect -> '\029'
  | Op_if -> '\030'
  | Op_while -> '\031'
  | Op_return -> '\032'
  | Op_break -> '\038'
  | Op_continue -> '\039'

let ending_op_byte = function
  | Op_returns -> '\033'
  | Op_branches -> '\034'

let opcode_byte = function
  | Number_op o -> number_op_byte o
  | Array_op o -> array_op_byte o
  | Test_op o -> test_op_byte o
  | Statement_op o -> statement_op_byte o
  | Ending_op o -> ending_op_byte o

let number_op_after = function
  | Op_constant -> Some Op_load
  | Op_load -> Some Op_load_global
  | Op_load_global -> Some Op_index
  | Op_index -> Some Op_length
  | Op_length -> Some Op_add
  | Op_add -> Some Op_subtract
  | Op_subtract -> Some Op_multiply
  | Op_multiply -> Some Op_divide
  | Op_divide -> Some Op_remainder
  | Op_remainder -> Some Op_sqrt
  | Op_sqrt -> Some Op_to_f64
  | Op_to_f64 -> Some Op_round_to_i64
  | Op_round_to_i64 -> Some Op_negate
  | Op_negate -> Some Op_call
  | Op_call -> Some Op_chosen
  | Op_chosen -> None

let array_op_after = function
  | Op_parameter -> Some Op_global_array
  | Op_global_array -> Some Op_chosen_array
  | Op_chosen_array -> None

let test_op_after = function
  | Op_and -> Some Op_or
  | Op_or -> Some Op_not
  | Op_not -> None

let statement_op_after = function
  | Op_store -> Some Op_store_global
  | Op_store_global -> Some Op_new_array
  | Op_new_array -> Some Op_store_index
  | Op_store_index -> Some Op_push
  | Op_push -> Some Op_fail_unless_same_length
  | Op_fail_unless_same_length -> Some Op_print
  | Op_print -> Some Op_line
  | Op_line -> Some Op_run
  | Op_run -> Some Op_expect
  | Op_expect -> Some Op_if
  | Op_if -> Some Op_while
  | Op_while -> Some Op_return
  | Op_return -> Some Op_break
  | Op_break -> Some Op_continue
  | Op_continue -> None

let ending_op_after = function
  | Op_returns -> Some Op_branches
  | Op_branches -> None

let opcodes =
  List.map (fun o -> Number_op o) (Vocabulary.listed number_op_after Op_constant)
  @ List.map (fun o -> Array_op o) (Vocabulary.listed array_op_after Op_parameter)
  @ List.map (fun o -> Test_op o) (Vocabulary.listed test_op_after Op_and)
  @ List.map (fun o -> Statement_op o) (Vocabulary.listed statement_op_after Op_store)
  @ List.map (fun o -> Ending_op o) (Vocabulary.listed ending_op_after Op_returns)

let byte_opcode byte = List.find_opt (fun o -> opcode_byte o = byte) opcodes

let u32 bytes n = Buffer.add_int32_le bytes (Int32.of_int n)
let tag bytes o = Buffer.add_char bytes (opcode_byte o)
let counted bytes encode items =
  u32 bytes (List.length items);
  List.iter (encode bytes) items

let operation_opcode = function
  | Add _ -> Op_add
  | Subtract _ -> Op_subtract
  | Multiply _ -> Op_multiply
  | Divide _ -> Op_divide
  | Remainder _ -> Op_remainder

let rec encode_number bytes = function
  | Constant n ->
      tag bytes (Number_op Op_constant);
      Buffer.add_int64_le bytes n
  | Load s ->
      tag bytes (Number_op Op_load);
      u32 bytes s
  | Load_global g ->
      tag bytes (Number_op Op_load_global);
      u32 bytes g
  | Index { array; index } ->
      tag bytes (Number_op Op_index);
      encode_array bytes array;
      encode_number bytes index
  | Length array ->
      tag bytes (Number_op Op_length);
      encode_array bytes array
  | Binary { operation; left; right } ->
      tag bytes (Number_op (operation_opcode operation));
      (match operation with
      | Add n | Subtract n | Multiply n | Divide n -> Buffer.add_char bytes (number_byte n)
      | Remainder integer -> Buffer.add_char bytes (type_byte integer));
      encode_number bytes left;
      encode_number bytes right
  | Sqrt argument ->
      tag bytes (Number_op Op_sqrt);
      encode_number bytes argument
  | To_f64 { integer; argument } ->
      tag bytes (Number_op Op_to_f64);
      Buffer.add_char bytes (type_byte integer);
      encode_number bytes argument
  | Round_to_i64 { rounding; argument } ->
      tag bytes (Number_op Op_round_to_i64);
      Buffer.add_char bytes (rounding_byte rounding);
      encode_number bytes argument
  | Negate { number; argument } ->
      tag bytes (Number_op Op_negate);
      Buffer.add_char bytes (number_byte number);
      encode_number bytes argument
  | Call { func; arguments } ->
      tag bytes (Number_op Op_call);
      u32 bytes func;
      List.iter (encode_argument bytes) arguments
  | Chosen { test; chosen; otherwise } ->
      tag bytes (Number_op Op_chosen);
      encode_test bytes test;
      encode_number bytes chosen;
      encode_number bytes otherwise

and encode_array bytes = function
  | Parameter s ->
      tag bytes (Array_op Op_parameter);
      u32 bytes s
  | Global_array index ->
      tag bytes (Array_op Op_global_array);
      u32 bytes index
  | Chosen_array { test; chosen; otherwise } ->
      tag bytes (Array_op Op_chosen_array);
      encode_test bytes test;
      encode_array bytes chosen;
      encode_array bytes otherwise

and encode_argument bytes = function Number_argument value -> encode_number bytes value | Array_argument array -> encode_array bytes array

and encode_test bytes = function
  | Compared { number; relation; left; right } ->
      Buffer.add_char bytes (number_byte number);
      Buffer.add_char bytes (relation_byte relation);
      encode_number bytes left;
      encode_number bytes right
  | And (left, right) ->
      tag bytes (Test_op Op_and);
      encode_test bytes left;
      encode_test bytes right
  | Or (left, right) ->
      tag bytes (Test_op Op_or);
      encode_test bytes left;
      encode_test bytes right
  | Not negated ->
      tag bytes (Test_op Op_not);
      encode_test bytes negated

let jump_op = function Vocabulary.Break -> Op_break | Vocabulary.Continue -> Op_continue
let encode_jump bytes jump = tag bytes (Statement_op (jump_op jump))
let never_jumped _ n = Vocabulary.never n

let rec encode_statement : type r j. (Buffer.t -> r -> unit) -> (Buffer.t -> j -> unit) -> Buffer.t -> (r, j) statement -> unit =
 fun encode_returned encode_jumped bytes -> function
  | Store { slot; value } ->
      tag bytes (Statement_op Op_store);
      u32 bytes slot;
      encode_number bytes value
  | Store_global { global; value } ->
      tag bytes (Statement_op Op_store_global);
      u32 bytes global;
      encode_number bytes value
  | New_array { index; number; elements } ->
      tag bytes (Statement_op Op_new_array);
      u32 bytes index;
      Buffer.add_char bytes (number_byte number);
      counted bytes encode_number elements
  | Store_index { array; index; value } ->
      tag bytes (Statement_op Op_store_index);
      encode_array bytes array;
      encode_number bytes index;
      encode_number bytes value
  | Push { array; value } ->
      tag bytes (Statement_op Op_push);
      encode_array bytes array;
      encode_number bytes value
  | Fail_unless_same_length { now; recorded } ->
      tag bytes (Statement_op Op_fail_unless_same_length);
      encode_number bytes now;
      encode_number bytes recorded
  | Print { number; ending; value } ->
      tag bytes (Statement_op Op_print);
      Buffer.add_char bytes (number_byte number);
      Buffer.add_char bytes (ending_byte ending);
      encode_number bytes value
  | Line { x1; y1; x2; y2 } ->
      tag bytes (Statement_op Op_line);
      List.iter (encode_number bytes) [ x1; y1; x2; y2 ]
  | Run { func; arguments } ->
      tag bytes (Statement_op Op_run);
      u32 bytes func;
      List.iter (encode_argument bytes) arguments
  | Expect { number; relation; at = { Vocabulary.line; column }; actual; expected } ->
      tag bytes (Statement_op Op_expect);
      Buffer.add_char bytes (number_byte number);
      Buffer.add_char bytes (relation_byte relation);
      u32 bytes line;
      u32 bytes column;
      encode_number bytes actual;
      encode_number bytes expected
  | If { test; chosen; otherwise } ->
      tag bytes (Statement_op Op_if);
      encode_test bytes test;
      counted bytes (encode_statement encode_returned encode_jumped) chosen;
      counted bytes (encode_statement encode_returned encode_jumped) otherwise
  | While { checks; test; body } ->
      tag bytes (Statement_op Op_while);
      counted bytes (encode_statement encode_returned never_jumped) checks;
      encode_test bytes test;
      counted bytes (encode_statement encode_returned encode_jump) body
  | Return r ->
      tag bytes (Statement_op Op_return);
      encode_returned bytes r
  | Loop_jump jump -> encode_jumped bytes jump

let rec encode_block bytes { statements; ending } =
  counted bytes (encode_statement encode_number never_jumped) statements;
  match ending with
  | Returns value ->
      tag bytes (Ending_op Op_returns);
      encode_number bytes value
  | Branches { test; chosen; otherwise } ->
      tag bytes (Ending_op Op_branches);
      encode_test bytes test;
      encode_block bytes chosen;
      encode_block bytes otherwise

let kind_byte = function Number_parameter -> '\000' | Array_parameter -> '\001'

let encode_header bytes parameters slots =
  counted bytes (fun bytes k -> Buffer.add_char bytes (kind_byte k)) parameters;
  u32 bytes slots

let encode { valued; void; main_slots; main; globals; arrays } =
  let bytes = Buffer.create 256 in
  u32 bytes globals;
  u32 bytes arrays;
  counted bytes (fun bytes (Valued_function { parameters; slots; block = _ }) -> encode_header bytes parameters slots) valued;
  counted bytes (fun bytes (Void_function { parameters; slots; statements = _ }) -> encode_header bytes parameters slots) void;
  u32 bytes main_slots;
  List.iter (fun (Valued_function { parameters = _; slots = _; block }) -> encode_block bytes block) valued;
  List.iter (fun (Void_function { parameters = _; slots = _; statements }) -> counted bytes (encode_statement (fun _ () -> ()) never_jumped) statements) void;
  counted bytes (encode_statement (fun _ n -> Vocabulary.never n) never_jumped) main;
  Buffer.contents bytes

let run checked = encode (lower checked)


exception Trap of Vocabulary.trap

module Growable : sig
  type t

  val make : Vocabulary.some_scalar -> Int64.t list -> t
  val width : t -> int
  val length : t -> int
  val get : t -> Int64.t -> Int64.t
  val set : t -> Int64.t -> Int64.t -> unit
  val push : t -> Int64.t -> unit
end = struct
  type t = { number : Vocabulary.some_scalar; mutable length : int; mutable elements : Bytes.t }

  let width grown = Vocabulary.element_bytes grown.number

  let loaded (Vocabulary.Some_scalar scalar) elements at =
    match scalar with
    | Vocabulary.Integer_scalar Vocabulary.U8 -> Int64.of_int (Bytes.get_uint8 elements at)
    | Vocabulary.Integer_scalar Vocabulary.U32 -> Int64.logand (Int64.of_int32 (Bytes.get_int32_le elements (4 * at))) 0xFFFFFFFFL
    | Vocabulary.Integer_scalar Vocabulary.I32 -> Int64.of_int32 (Bytes.get_int32_le elements (4 * at))
    | Vocabulary.Integer_scalar (Vocabulary.U64 | Vocabulary.I64) | Vocabulary.F64_scalar -> Bytes.get_int64_le elements (8 * at)

  let stored (Vocabulary.Some_scalar scalar) elements at value =
    match scalar with
    | Vocabulary.Integer_scalar Vocabulary.U8 -> Bytes.set_uint8 elements at (Int64.to_int value land 0xff)
    | Vocabulary.Integer_scalar (Vocabulary.U32 | Vocabulary.I32) -> Bytes.set_int32_le elements (4 * at) (Int64.to_int32 value)
    | Vocabulary.Integer_scalar (Vocabulary.U64 | Vocabulary.I64) | Vocabulary.F64_scalar -> Bytes.set_int64_le elements (8 * at) value

  let make number items =
    let length = List.length items in
    let elements = Bytes.make (Vocabulary.element_bytes number * max 1 length) '\000' in
    List.iteri (fun k item -> stored number elements k item) items;
    { number; length; elements }

  let length grown = grown.length

  let within grown index =
    if Int64.unsigned_compare index (Int64.of_int grown.length) >= 0 then raise (Trap Vocabulary.Index_out_of_bounds)
    else Int64.to_int index

  let get grown index = loaded grown.number grown.elements (within grown index)
  let set grown index value = stored grown.number grown.elements (within grown index) value

  let larger grown =
    let bytes = Bytes.length grown.elements in
    match Bytes.make (2 * bytes) '\000' with
    | exception (Out_of_memory | Invalid_argument _) -> raise (Trap Vocabulary.Machine_out_of_memory)
    | block ->
        Bytes.blit grown.elements 0 block 0 bytes;
        block

  let push grown value =
    if grown.length * width grown = Bytes.length grown.elements then grown.elements <- larger grown;
    stored grown.number grown.elements grown.length value;
    grown.length <- grown.length + 1
end


exception Undecodable_at of int

type header = { parameters : kind list; slots : int }
type scope = { held : kind array; room : int }

let byte_kind = function '\000' -> Some Number_parameter | '\001' -> Some Array_parameter | _ -> None

let decode bytes =
  let length = String.length bytes in
  let at = ref 0 in
  let seen = ref [] in
  let fail_at i = raise (Undecodable_at i) in
  let byte () =
    if !at >= length then fail_at !at
    else
      let found = bytes.[!at] in
      incr at;
      found
  in
  let read_as of_byte =
    let start = !at in
    match of_byte (byte ()) with Some found -> found | None -> fail_at start
  in
  let u32 () =
    let start = !at in
    if start + 4 > length then fail_at start
    else
      let n = Int32.to_int (String.get_int32_le bytes start) in
      if n < 0 then fail_at start
      else (
        at := start + 4;
        n)
  in
  let i64 () =
    let start = !at in
    if start + 8 > length then fail_at start
    else (
      at := start + 8;
      String.get_int64_le bytes start)
  in
  let below limit =
    let start = !at in
    let n = u32 () in
    if n < limit then n else fail_at start
  in
  let counted read =
    let rec go left = if left = 0 then [] else let found = read () in found :: go (left - 1) in
    go (u32 ())
  in
  let globals = u32 () in
  let arrays = u32 () in
  let header () =
    let start = !at in
    let parameters = counted (fun () -> read_as byte_kind) in
    let slots = u32 () in
    if slots < List.length parameters then fail_at start else { parameters; slots }
  in
  let valued_headers = Array.of_list (counted header) in
  let void_headers = Array.of_list (counted header) in
  let main_slots = u32 () in
  let opcode () =
    let start = !at in
    let o = read_as byte_opcode in
    seen := o :: !seen;
    (o, start)
  in
  let number_slot scope =
    let start = !at in
    let s = below scope.room in
    if s < Array.length scope.held && scope.held.(s) = Array_parameter then fail_at start else s
  in
  let rec number scope =
    match opcode () with
    | Number_op Op_constant, _ -> Constant (i64 ())
    | Number_op Op_load, _ -> Load (number_slot scope)
    | Number_op Op_load_global, _ -> Load_global (below globals)
    | Number_op Op_index, _ ->
        let array = array_of scope in
        let index = number scope in
        Index { array; index }
    | Number_op Op_length, _ -> Length (array_of scope)
    | Number_op Op_add, _ -> binary scope (Add (read_as byte_number))
    | Number_op Op_subtract, _ -> binary scope (Subtract (read_as byte_number))
    | Number_op Op_multiply, _ -> binary scope (Multiply (read_as byte_number))
    | Number_op Op_divide, _ -> binary scope (Divide (read_as byte_number))
    | Number_op Op_remainder, _ ->
        let integer = read_as byte_type in
        binary scope (Remainder integer)
    | Number_op Op_sqrt, _ -> Sqrt (number scope)
    | Number_op Op_to_f64, _ ->
        let integer = read_as byte_type in
        To_f64 { integer; argument = number scope }
    | Number_op Op_round_to_i64, _ ->
        let rounding = read_as byte_rounding in
        Round_to_i64 { rounding; argument = number scope }
    | Number_op Op_negate, _ ->
        let n = read_as byte_number in
        Negate { number = n; argument = number scope }
    | Number_op Op_call, _ ->
        let func = below (Array.length valued_headers) in
        Call { func; arguments = arguments scope valued_headers.(func) }
    | Number_op Op_chosen, _ ->
        let test = test_of scope in
        let chosen = number scope in
        let otherwise = number scope in
        Chosen { test; chosen; otherwise }
    | (Array_op _ | Statement_op _ | Ending_op _ | Test_op _), start ->
        fail_at start
  and binary scope operation =
    let left = number scope in
    let right = number scope in
    Binary { operation; left; right }
  and array_of scope =
    match opcode () with
    | Array_op Op_parameter, _ ->
        let start = !at in
        let s = u32 () in
        if s < Array.length scope.held && scope.held.(s) = Array_parameter then Parameter s else fail_at start
    | Array_op Op_global_array, _ -> Global_array (below arrays)
    | Array_op Op_chosen_array, _ ->
        let test = test_of scope in
        let chosen = array_of scope in
        let otherwise = array_of scope in
        Chosen_array { test; chosen; otherwise }
    | (Number_op _ | Statement_op _ | Ending_op _ | Test_op _), start ->
        fail_at start
  and arguments scope { parameters; slots = _ } =
    each (function Number_parameter -> Number_argument (number scope) | Array_parameter -> Array_argument (array_of scope)) parameters
  and test_of scope =
    match if !at < length then byte_opcode bytes.[!at] else None with
    | Some (Test_op Op_and) ->
        ignore (opcode ());
        let left = test_of scope in
        let right = test_of scope in
        And (left, right)
    | Some (Test_op Op_or) ->
        ignore (opcode ());
        let left = test_of scope in
        let right = test_of scope in
        Or (left, right)
    | Some (Test_op Op_not) ->
        ignore (opcode ());
        Not (test_of scope)
    | Some (Number_op _ | Array_op _ | Statement_op _ | Ending_op _)
    | None ->
        let n = read_as byte_number in
        let relation = read_as byte_relation in
        let left = number scope in
        let right = number scope in
        Compared { number = n; relation; left; right }
  in
  let jump_refused start _ = fail_at start in
  let rec statement : type r j. scope -> (int -> r) -> (int -> Vocabulary.jump -> j) -> (r, j) statement =
   fun scope returned jumped ->
    match opcode () with
    | Statement_op Op_store, _ ->
        let slot = number_slot scope in
        Store { slot; value = number scope }
    | Statement_op Op_store_global, _ ->
        let global = below globals in
        Store_global { global; value = number scope }
    | Statement_op Op_new_array, _ ->
        let index = below arrays in
        let n = read_as byte_number in
        New_array { index; number = n; elements = counted (fun () -> number scope) }
    | Statement_op Op_store_index, _ ->
        let array = array_of scope in
        let index = number scope in
        let value = number scope in
        Store_index { array; index; value }
    | Statement_op Op_push, _ ->
        let array = array_of scope in
        Push { array; value = number scope }
    | Statement_op Op_fail_unless_same_length, _ ->
        let now = number scope in
        let recorded = number scope in
        Fail_unless_same_length { now; recorded }
    | Statement_op Op_print, _ ->
        let n = read_as byte_number in
        let ending = read_as byte_ending in
        Print { number = n; ending; value = number scope }
    | Statement_op Op_line, _ ->
        let x1 = number scope in
        let y1 = number scope in
        let x2 = number scope in
        let y2 = number scope in
        Line { x1; y1; x2; y2 }
    | Statement_op Op_run, _ ->
        let func = below (Array.length void_headers) in
        Run { func; arguments = arguments scope void_headers.(func) }
    | Statement_op Op_expect, _ ->
        let n = read_as byte_number in
        let relation = read_as byte_relation in
        let line = u32 () in
        let column = u32 () in
        let actual = number scope in
        let expected = number scope in
        Expect { number = n; relation; at = { Vocabulary.line; column }; actual; expected }
    | Statement_op Op_if, _ ->
        let test = test_of scope in
        let chosen = counted (fun () -> statement scope returned jumped) in
        let otherwise = counted (fun () -> statement scope returned jumped) in
        If { test; chosen; otherwise }
    | Statement_op Op_while, _ ->
        let checks = counted (fun () -> statement scope returned jump_refused) in
        let test = test_of scope in
        let body = counted (fun () -> statement scope returned (fun _ jump -> jump)) in
        While { checks; test; body }
    | Statement_op Op_return, start -> Return (returned start)
    | Statement_op Op_break, start -> Loop_jump (jumped start Vocabulary.Break)
    | Statement_op Op_continue, start -> Loop_jump (jumped start Vocabulary.Continue)
    | (Number_op _ | Array_op _ | Ending_op _ | Test_op _), start ->
        fail_at start
  in
  let rec block scope =
    let statements = counted (fun () -> statement scope (fun _ -> number scope) jump_refused) in
    match opcode () with
    | Ending_op Op_returns, _ -> { statements; ending = Returns (number scope) }
    | Ending_op Op_branches, _ ->
        let test = test_of scope in
        let chosen = block scope in
        let otherwise = block scope in
        { statements; ending = Branches { test; chosen; otherwise } }
    | (Number_op _ | Array_op _ | Statement_op _ | Test_op _), start ->
        fail_at start
  in
  let scope_of { parameters; slots } = { held = Array.of_list parameters; room = slots } in
  let valued = each (fun ({ parameters; slots } as found) -> Valued_function { parameters; slots; block = block (scope_of found) }) (Array.to_list valued_headers) in
  let void =
    each (fun ({ parameters; slots } as found) -> Void_function { parameters; slots; statements = counted (fun () -> statement (scope_of found) (fun _ -> ()) jump_refused) }) (Array.to_list void_headers)
  in
  let main_scope = { held = [||]; room = main_slots } in
  let statements = counted (fun () -> statement main_scope fail_at jump_refused) in
  if !at <> length then fail_at !at
  else ({ valued; void; main_slots; main = statements; globals; arrays }, List.rev !seen)

let read bytes = match decode bytes with found, _ -> Ok found | exception Undecodable_at at_byte -> Error { at_byte }
let opcodes_in bytes = match decode bytes with _, seen -> Ok seen | exception Undecodable_at at_byte -> Error { at_byte }

exception Returned of Int64.t
exception Left
exception Jumped of Vocabulary.jump

let overflow integer = raise (Trap (Vocabulary.Overflow integer))

let narrow integer result =
  if Int64.compare result (Vocabulary.value_bits (Vocabulary.least integer)) < 0 || Int64.compare result (Vocabulary.value_bits (Vocabulary.largest integer)) > 0
  then overflow integer
  else result

let integer_holds integer relation a b =
  let order =
    match Vocabulary.signedness integer with
    | Vocabulary.Unsigned -> Int64.unsigned_compare a b
    | Vocabulary.Signed -> Int64.compare a b
  in
  match relation with
  | Vocabulary.Less -> order < 0
  | Vocabulary.Less_equal -> order <= 0
  | Vocabulary.Greater -> order > 0
  | Vocabulary.Greater_equal -> order >= 0
  | Vocabulary.Equal -> order = 0
  | Vocabulary.Not_equal -> order <> 0

let f64_holds relation a b =
  let x = Int64.float_of_bits a and y = Int64.float_of_bits b in
  match relation with
  | Vocabulary.Less -> x < y
  | Vocabulary.Less_equal -> x <= y
  | Vocabulary.Greater -> x > y
  | Vocabulary.Greater_equal -> x >= y
  | Vocabulary.Equal -> x = y
  | Vocabulary.Not_equal -> x <> y

let holds number relation a b =
  match number with Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer) -> integer_holds integer relation a b | Vocabulary.Some_scalar Vocabulary.F64_scalar -> f64_holds relation a b

exception Expect_failure of string
exception Claim_broken of string

let add integer a b =
  let sum = Int64.add a b in
  match integer with
  | Vocabulary.I64 -> if Int64.compare (Int64.logand (Int64.logxor a sum) (Int64.logxor b sum)) 0L < 0 then overflow integer else sum
  | Vocabulary.U64 -> if Int64.unsigned_compare sum a < 0 then overflow integer else sum
  | Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 -> narrow integer sum

let subtract integer a b =
  let difference = Int64.sub a b in
  match integer with
  | Vocabulary.I64 ->
      if Int64.compare (Int64.logand (Int64.logxor a b) (Int64.logxor a difference)) 0L < 0 then overflow integer
      else difference
  | Vocabulary.U64 -> if Int64.unsigned_compare a b < 0 then overflow integer else difference
  | Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 -> narrow integer difference

let multiply integer a b =
  let product = Int64.mul a b in
  match integer with
  | Vocabulary.I64 ->
      let wrapped =
        if Int64.equal b (-1L) then Int64.equal a Int64.min_int
        else if Int64.equal b 0L then false
        else not (Int64.equal (Int64.div product b) a)
      in
      if wrapped then overflow integer else product
  | Vocabulary.U64 ->
      if (not (Int64.equal b 0L)) && not (Int64.equal (Int64.unsigned_div product b) a) then overflow integer
      else product
  | Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 -> narrow integer product

let nonzero b = if Int64.equal b 0L then raise (Trap Vocabulary.Division_by_zero)

let quotient integer a b =
  nonzero b;
  match integer with
  | Vocabulary.I64 -> if Int64.equal b (-1L) then (if Int64.equal a Int64.min_int then overflow integer else Int64.neg a) else Int64.div a b
  | Vocabulary.I32 -> if Int64.equal b (-1L) then narrow integer (Int64.neg a) else Int64.div a b
  | Vocabulary.U8 | Vocabulary.U32 | Vocabulary.U64 -> Int64.unsigned_div a b

let remainder integer a b =
  nonzero b;
  match integer with
  | Vocabulary.I64 | Vocabulary.I32 -> if Int64.equal b (-1L) then 0L else Int64.rem a b
  | Vocabulary.U8 | Vocabulary.U32 | Vocabulary.U64 -> Int64.unsigned_rem a b

let text integer value =
  match Vocabulary.signedness integer with
  | Vocabulary.Unsigned -> Printf.sprintf "%Lu" value
  | Vocabulary.Signed -> Int64.to_string value

let shown number value = match number with Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer) -> text integer value | Vocabulary.Some_scalar Vocabulary.F64_scalar -> Vocabulary.f64_text value

let f64 operation a b = Int64.bits_of_float (operation (Int64.float_of_bits a) (Int64.float_of_bits b))

let ties_to_even x =
  let below = Float.floor x in
  let part = x -. below in
  if part > 0.5 then below +. 1.0 else if part < 0.5 then below else if Float.rem below 2.0 = 0.0 then below else below +. 1.0

let rounded_i64 rounding value =
  let x = Int64.float_of_bits value in
  let rounded = match rounding with Vocabulary.Ties_to_even -> ties_to_even x | Vocabulary.Toward_zero -> x in
  if rounded >= -9223372036854775808.0 && rounded < 9223372036854775808.0 then Int64.of_float rounded else raise (Trap Vocabulary.No_i64)

let to_f64 integer value =
  match integer with
  | Vocabulary.U64 when Int64.compare value 0L < 0 ->
      let halved = Int64.logor (Int64.shift_right_logical value 1) (Int64.logand value 1L) in
      Int64.bits_of_float (2.0 *. Int64.to_float halved)
  | Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.U64 | Vocabulary.I64 -> Int64.bits_of_float (Int64.to_float value)

let operate operation a b =
  match operation with
  | Add (Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer)) -> add integer a b
  | Subtract (Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer)) -> subtract integer a b
  | Multiply (Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer)) -> multiply integer a b
  | Divide (Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer)) -> quotient integer a b
  | Add (Vocabulary.Some_scalar Vocabulary.F64_scalar) -> f64 ( +. ) a b
  | Subtract (Vocabulary.Some_scalar Vocabulary.F64_scalar) -> f64 ( -. ) a b
  | Multiply (Vocabulary.Some_scalar Vocabulary.F64_scalar) -> f64 ( *. ) a b
  | Divide (Vocabulary.Some_scalar Vocabulary.F64_scalar) -> f64 ( /. ) a b
  | Remainder integer -> remainder integer a b

let negated number value =
  match number with
  | Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer) -> subtract integer 0L value
  | Vocabulary.Some_scalar Vocabulary.F64_scalar -> Int64.logxor value Int64.min_int

let execute ~emit { valued; void; main_slots; main; globals; arrays } =
  let valued = Array.of_list valued in
  let void = Array.of_list void in
  let globals = Array.make globals 0L in
  let heap = Array.make arrays None in
  let used = ref 0 in
  let charged bytes = if !used + bytes > Vocabulary.heap_budget_bytes then raise (Trap Vocabulary.Out_of_memory) else used := !used + bytes in
  let made index = match heap.(index) with Some elements -> elements | None -> failwith "kava_vm: an array read before it is made" in
  let rec number depth frame = function
    | Constant n -> n
    | Load s -> frame.(s)
    | Load_global g -> globals.(g)
    | Index { array; index } ->
        let held = reference depth frame array in
        let at = number depth frame index in
        Growable.get (made held) at
    | Length array -> Int64.of_int (Growable.length (made (reference depth frame array)))
    | Binary { operation; left; right } ->
        let a = number depth frame left in
        let b = number depth frame right in
        operate operation a b
    | Sqrt argument -> Int64.bits_of_float (Float.sqrt (Int64.float_of_bits (number depth frame argument)))
    | To_f64 { integer; argument } -> to_f64 integer (number depth frame argument)
    | Round_to_i64 { rounding; argument } -> rounded_i64 rounding (number depth frame argument)
    | Negate { number = n; argument } -> negated n (number depth frame argument)
    | Call { func; arguments } -> (
        let values = passed depth frame arguments in
        let (Valued_function { parameters = _; slots; block }) = valued.(func) in
        let callee = entered depth slots values in
        match given (depth + 1) callee block with value -> value | exception Returned value -> value)
    | Chosen { test; chosen; otherwise } -> if holds_test depth frame test then number depth frame chosen else number depth frame otherwise
  and reference depth frame = function
    | Parameter s -> Int64.to_int frame.(s)
    | Global_array index -> index
    | Chosen_array { test; chosen; otherwise } -> if holds_test depth frame test then reference depth frame chosen else reference depth frame otherwise
  and passed depth frame arguments =
    each
      (function
        | Number_argument value -> number depth frame value
        | Array_argument array -> Int64.of_int (reference depth frame array))
      arguments
  and entered depth slots values =
    if depth >= Vocabulary.depth_limit then raise (Trap Vocabulary.Call_too_deep)
    else
      let callee = Array.make slots 0L in
      List.iteri (fun k value -> callee.(k) <- value) values;
      callee
  and holds_test depth frame = function
    | Compared { number = n; relation; left; right } ->
        let a = number depth frame left in
        let b = number depth frame right in
        holds n relation a b
    | And (left, right) -> holds_test depth frame left && holds_test depth frame right
    | Or (left, right) -> holds_test depth frame left || holds_test depth frame right
    | Not negated -> not (holds_test depth frame negated)
  and given depth frame { statements; ending } =
    run depth frame (fun value -> raise (Returned (number depth frame value))) Vocabulary.never statements;
    match ending with
    | Returns value -> number depth frame value
    | Branches { test; chosen; otherwise } -> given depth frame (if holds_test depth frame test then chosen else otherwise)
  and run : type r j. int -> Int64.t array -> (r -> unit) -> (j -> unit) -> (r, j) statement list -> unit =
   fun depth frame returned jumped statements -> List.iter (statement depth frame returned jumped) statements
  and statement : type r j. int -> Int64.t array -> (r -> unit) -> (j -> unit) -> (r, j) statement -> unit =
   fun depth frame returned jumped -> function
    | Store { slot; value } -> frame.(slot) <- number depth frame value
    | Store_global { global; value } -> globals.(global) <- number depth frame value
    | New_array { index; number = n; elements } ->
        let items = each (number depth frame) elements in
        charged (Vocabulary.element_bytes n * List.length items);
        heap.(index) <- Some (Growable.make n items)
    | Store_index { array; index; value } ->
        let held = reference depth frame array in
        let at = number depth frame index in
        let v = number depth frame value in
        Growable.set (made held) at v
    | Push { array; value } ->
        let held = reference depth frame array in
        let v = number depth frame value in
        let grown = made held in
        charged (Growable.width grown);
        Growable.push grown v
    | Fail_unless_same_length { now; recorded } ->
        let n = number depth frame now in
        let r = number depth frame recorded in
        if not (Int64.equal n r) then
          raise (Claim_broken "kava_vm: a range loop's fixed-lengths claim is broken, which is a bug in kava: a listed array's length changed inside the loop\n")
    | Print { number = n; ending; value } ->
        let v = number depth frame value in
        emit (Printed (shown n v ^ match ending with Vocabulary.Newline -> "\n" | Vocabulary.Same_line -> ""))
    | Line { x1; y1; x2; y2 } ->
        let x1 = number depth frame x1 in
        let y1 = number depth frame y1 in
        let x2 = number depth frame x2 in
        let y2 = number depth frame y2 in
        emit (Drew { x1; y1; x2; y2 })
    | Run { func; arguments } -> (
        let values = passed depth frame arguments in
        let (Void_function { parameters = _; slots; statements }) = void.(func) in
        let callee = entered depth slots values in
        match run (depth + 1) callee (fun () -> raise Left) Vocabulary.never statements with () -> () | exception Left -> ())
    | Expect { number = n; relation; at; actual; expected } ->
        let a = number depth frame actual in
        let e = number depth frame expected in
        if not (holds n relation a e) then
          let piece = function Vocabulary.Text text -> text | Vocabulary.Got -> shown n a | Vocabulary.Expected -> shown n e in
          raise (Expect_failure (String.concat "" (List.map piece (Vocabulary.expect_message at relation))))
    | If { test; chosen; otherwise } -> run depth frame returned jumped (if holds_test depth frame test then chosen else otherwise)
    | While { checks; test; body } as loop -> (
        run depth frame returned Vocabulary.never checks;
        if holds_test depth frame test then
          match run depth frame returned (fun jump -> raise (Jumped jump)) body with
          | () -> statement depth frame returned jumped loop
          | exception Jumped Vocabulary.Continue -> statement depth frame returned jumped loop
          | exception Jumped Vocabulary.Break -> ())
    | Return r -> returned r
    | Loop_jump jump -> jumped jump
  in
  match run 0 (Array.make main_slots 0L) Vocabulary.never Vocabulary.never main with
  | () -> Finished
  | exception Trap trap -> Trapped trap
  | exception Expect_failure message -> Failed message
  | exception Claim_broken message -> Broken message
