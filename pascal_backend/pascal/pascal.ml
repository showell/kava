type slot = Local of int | Global of int | Temporary of int
type value = Slot of slot | Bits of Int64.t

type computed =
  | Copy of value
  | Integer_arithmetic of { operation : Vocabulary.integer_valued Vocabulary.operator; integer : Vocabulary.integer; left : value; right : value }
  | Call of { func : int; arguments : value list }
  | Index of { reference : value; index : value }
  | Length of value
  | F64_arithmetic of { operation : Vocabulary.f64_valued Vocabulary.operator; left : value; right : value }
  | F64_negate of value
  | To_f64 of { integer : Vocabulary.integer; value : value }
  | Rounded_to_i64 of { rounding : Vocabulary.rounding; value : value }
  | Sqrt of value

type condition = { number : Vocabulary.some_scalar; relation : Vocabulary.relation; left : value; right : value }

type statement =
  | Set of { slot : slot; computed : computed }
  | If of { condition : condition; chosen : statement list; otherwise : statement list }
  | While of { test : statement list; condition : condition; body : statement list }
  | Print of { number : Vocabulary.some_scalar; ending : Vocabulary.ending; value : value }
  | Draw_line of { x1 : value; y1 : value; x2 : value; y2 : value }
  | Fail_unless of { at : Vocabulary.position; condition : condition }
  | Run of { func : int; arguments : value list }
  | Make_array of { global : int; kind : int; elements : value list }
  | Assign_index of { reference : value; index : value; value : value }
  | Push of { reference : value; value : value }
  | Give of value
  | Leave
  | Break
  | Continue

type gives = Gives_value | Gives_nothing

type kava_function = { index : int; parameters : int; locals : int; temporaries : int; gives : gives; body : statement list }

type program = {
  globals : int;
  functions : kava_function list;
  main_locals : int;
  main_temporaries : int;
  arrays : int;
  main : statement list;
}

type temporaries = { mutable next : int }

let array_kind (Vocabulary.Some_scalar scalar) =
  match scalar with
  | Vocabulary.Integer_scalar Vocabulary.U8 -> 1
  | Vocabulary.Integer_scalar Vocabulary.U32 -> 4
  | Vocabulary.Integer_scalar Vocabulary.I32 -> -4
  | Vocabulary.Integer_scalar (Vocabulary.U64 | Vocabulary.I64) | Vocabulary.F64_scalar -> 8

let temporary counter =
  let k = counter.next in
  counter.next <- k + 1;
  Temporary k

let integer_of : Vocabulary.integer_valued Vocabulary.scalar -> Vocabulary.integer = function Vocabulary.Integer_scalar integer -> integer

let binary : type k. k Vocabulary.operator -> k Vocabulary.scalar -> value -> value -> computed =
 fun operator scalar left right ->
  match scalar with
  | Vocabulary.F64_scalar -> F64_arithmetic { operation = operator; left; right }
  | Vocabulary.Integer_scalar integer -> Integer_arithmetic { operation = operator; integer; left; right }

let into counter before computed =
  let slot = temporary counter in
  (before @ [ Set { slot; computed } ], Slot slot)

let left_to_right lower items =
  List.fold_left
    (fun (before, values) item ->
      let more, value = lower item in
      (before @ more, values @ [ value ]))
    ([], []) items

let local_slot local = Local (Check.Frame_slot.index (Check.Local.frame_slot local))
let array_slot local = Local (Check.Frame_slot.index (Check.Array_local.frame_slot local))

let reference = function
  | Check.Local_held local -> Slot (array_slot local)
  | Check.Global_held global -> Bits (Int64.of_int (Check.Array_global.index global))

let rec operand : type k. temporaries -> k Check.operand -> statement list * value =
 fun counter -> function
  | Check.Constant value -> ([], Bits (Vocabulary.value_bits value))
  | Check.F64_constant f -> ([], Bits (Vocabulary.F64.bits f))
  | Check.Sqrt argument ->
      let before, value = expr counter argument in
      into counter before (Sqrt value)
  | Check.To_f64 argument ->
      let before, value = expr counter argument in
      into counter before (To_f64 { integer = integer_of (Check.expr_scalar argument); value })
  | Check.Rounded_to_i64 { argument; rounding } ->
      let before, value = expr counter argument in
      into counter before (Rounded_to_i64 { rounding; value })
  | Check.Read local -> ([], Slot (local_slot local))
  | Check.Read_global global -> ([], Slot (Global (Check.Global.index global)))
  | Check.Call { func; arguments } ->
      let before, values = argument_values counter arguments in
      into counter before (Call { func = Check.Func.index func; arguments = values })
  | Check.Index { held; index } ->
      let before, i = arithmetic counter index in
      into counter before (Index { reference = reference held; index = i })
  | Check.Index_proved proof ->
      into counter [] (Index { reference = reference (Check.Proof.held proof); index = Slot (local_slot (Check.Proof.counter proof)) })
  | Check.Length held -> into counter [] (Length (reference held))
  | Check.Widened { argument; wider = _ } -> expr counter argument
  | Check.Negate negated ->
      let before, value = arithmetic counter negated in
      into counter before
        (match Check.arithmetic_scalar negated with
        | Vocabulary.Integer_scalar integer -> Integer_arithmetic { operation = Vocabulary.Subtract; integer; left = Bits 0L; right = value }
        | Vocabulary.F64_scalar -> F64_negate value)
  | Check.Chosen { condition; chosen; otherwise } -> expr counter (Check.Choose { condition; chosen; otherwise })

and argument_values counter arguments =
  left_to_right
    (function
      | Check.Scalar_argument { parameter = _; value } -> expr counter value
      | Check.Array_argument { parameter = _; array } -> array_expr counter array)
    arguments

and array_expr : type k. temporaries -> k Check.array_expr -> statement list * value =
 fun counter -> function
  | Check.Held held -> ([], reference held)
  | Check.Choose_held { condition; chosen; otherwise } ->
      choice counter condition (fun () -> array_expr counter chosen) (fun () -> array_expr counter otherwise)

and arithmetic : type k. temporaries -> k Check.arithmetic -> statement list * value =
 fun counter -> function
  | Check.Operand o -> operand counter o
  | Check.Binary (operator, left, right) ->
      let before_left, l = arithmetic counter left in
      let before_right, r = arithmetic counter right in
      into counter (before_left @ before_right) (binary operator (Check.arithmetic_scalar left) l r)

and expr : type k. temporaries -> k Check.expr -> statement list * value =
 fun counter -> function
  | Check.Arithmetic a -> arithmetic counter a
  | Check.Choose { condition; chosen; otherwise } ->
      choice counter condition (fun () -> expr counter chosen) (fun () -> expr counter otherwise)

and choice counter tested chosen otherwise =
  let before, condition = condition counter tested in
  let slot = temporary counter in
  let before_chosen, c = chosen () in
  let before_otherwise, o = otherwise () in
  ( before
    @ [ If
          {
            condition;
            chosen = before_chosen @ [ Set { slot; computed = Copy c } ];
            otherwise = before_otherwise @ [ Set { slot; computed = Copy o } ];
          } ],
    Slot slot )

and comparison counter = function
  | Check.Compare (relation, left, right) ->
      let before_left, l = arithmetic counter left in
      let before_right, r = arithmetic counter right in
      ( before_left @ before_right,
        { number = Vocabulary.Some_scalar (Check.arithmetic_scalar left); relation; left = l; right = r } )

and condition counter = function
  | Check.Compared compared -> comparison counter compared
  | (Check.And _ | Check.Or _ | Check.Not _) as compound ->
      let slot = temporary counter in
      (holds_into counter slot compound, flag_set slot)

and holds_into counter slot = function
  | Check.Compared compared ->
      let before, tested = comparison counter compared in
      before @ [ If { condition = tested; chosen = [ flag slot 1L ]; otherwise = [ flag slot 0L ] } ]
  | Check.And (left, right) ->
      let left = holds_into counter slot left in
      let right = holds_into counter slot right in
      left @ [ If { condition = flag_set slot; chosen = right; otherwise = [] } ]
  | Check.Or (left, right) ->
      let left = holds_into counter slot left in
      let right = holds_into counter slot right in
      left @ [ If { condition = flag_set slot; chosen = []; otherwise = right } ]
  | Check.Not negated -> holds_into counter slot negated @ [ If { condition = flag_set slot; chosen = [ flag slot 0L ]; otherwise = [ flag slot 1L ] } ]

and flag slot bits = Set { slot; computed = Copy (Bits bits) }
and flag_set slot = { number = Vocabulary.Some_scalar Vocabulary.i64_scalar; relation = Vocabulary.Not_equal; left = Slot slot; right = Bits 0L }

let assigned counter slot value =
  let before, v = expr counter value in
  before @ [ Set { slot; computed = Copy v } ]

let initialized counter (Check.Store { local; init }) = assigned counter (local_slot local) init

let loop_jumped stepped = function Vocabulary.Break -> [ Break ] | Vocabulary.Continue -> stepped () @ [ Continue ]

let rec step : type a j. temporaries -> (a -> statement list) -> (j -> statement list) -> (a, j) Check.step -> statement list =
 fun counter returning jumping -> function
  | Check.Print { ending; value } ->
      let number = Vocabulary.Some_scalar (Check.expr_scalar value) in
      let before, v = expr counter value in
      before @ [ Print { number; ending; value = v } ]
  | Check.Draw_line { x1; y1; x2; y2 } ->
      let before_x1, x1 = expr counter x1 in
      let before_y1, y1 = expr counter y1 in
      let before_x2, x2 = expr counter x2 in
      let before_y2, y2 = expr counter y2 in
      before_x1 @ before_y1 @ before_x2 @ before_y2 @ [ Draw_line { x1; y1; x2; y2 } ]
  | Check.Assign { local; value } -> assigned counter (local_slot (Check.Let_local.local local)) value
  | Check.Assign_index { held; index; value } ->
      let before_index, i = arithmetic counter index in
      let before_value, v = expr counter value in
      before_index @ before_value @ [ Assign_index { reference = reference held; index = i; value = v } ]
  | Check.Assign_proved { proof; value } ->
      let before, v = expr counter value in
      before
      @ [ Assign_index
            {
              reference = reference (Check.Proof.held proof);
              index = Slot (local_slot (Check.Proof.counter proof));
              value = v;
            } ]
  | Check.Push { held; value } ->
      let before, v = expr counter value in
      before @ [ Push { reference = reference held; value = v } ]
  | Check.Expect { at; relation; actual; expected } ->
      let number = Vocabulary.Some_scalar (Check.arithmetic_scalar actual) in
      let before_actual, a = arithmetic counter actual in
      let before_expected, e = arithmetic counter expected in
      before_actual @ before_expected @ [ Fail_unless { at; condition = { number; relation; left = a; right = e } } ]
  | Check.If { condition = tested; chosen; otherwise } ->
      let before, condition = condition counter tested in
      before
      @ [ If
            {
              condition;
              chosen = List.concat_map (statement counter returning jumping) chosen;
              otherwise = List.concat_map (statement counter returning jumping) otherwise;
            } ]
  | Check.Run { func; arguments } ->
      let before, values = argument_values counter arguments in
      before @ [ Run { func = Check.Func.index func; arguments = values } ]
  | Check.Return r -> returning r
  | Check.Loop_jump jump -> jumping jump
  | Check.Loop found -> loop counter returning found

and looped : type a j. temporaries -> (a -> statement list) -> (j -> statement list) -> (a, j) Check.looped -> statement list =
 fun counter returning jumping -> function
  | Check.Bind_each found -> initialized counter found
  | Check.Each s -> step counter returning jumping s

and loop : type a. temporaries -> (a -> statement list) -> a Check.loop -> statement list =
 fun counter returning -> function
  | Check.While { condition = tested; body } ->
      let test, condition = condition counter tested in
      [ While { test; condition; body = List.concat_map (looped counter returning (loop_jumped (fun () -> []))) body } ]
  | Check.Range { counter = c; limit; lo; hi; body; lengths = _; guard = _ } ->
      let { Check.set_counter; set_limit; condition; body; step } = Check.range_loop ~counter:c ~limit ~lo ~hi body in
      let test, condition = comparison counter condition in
      let { Check.counter = stepped_counter; next } = step in
      let step_code () = assigned counter (local_slot stepped_counter) next in
      let looped_body = List.concat_map (looped counter returning (loop_jumped step_code)) body in
      let stepped = step_code () in
      initialized counter set_counter @ initialized counter set_limit @ [ While { test; condition; body = looped_body @ stepped } ]

and statement : type a j. temporaries -> (a -> statement list) -> (j -> statement list) -> (a, j) Check.statement -> statement list =
 fun counter returning jumping -> function
  | Check.Bind found -> initialized counter found
  | Check.Step s -> step counter returning jumping s

let top counter = function
  | Check.Set_global { global; init } -> assigned counter (Global (Check.Global.index global)) init
  | Check.Set_array_global { global; elements } ->
      let before, values = left_to_right (expr counter) elements in
      before @ [ Make_array { global = Check.Array_global.index global; kind = array_kind (Vocabulary.Some_scalar (Check.held_scalar (Check.Global_held global))); elements = values } ]
  | Check.Statement s -> statement counter Vocabulary.never Vocabulary.never s

let kava_function f =
  let counter = { next = 0 } in
  let parameters = List.length (Check.function_parameters f) in
  let give value =
    let before, v = expr counter value in
    before @ [ Give v ]
  in
  let gives, body =
    match f with
    | Check.Valued { id = _; body = Check.Valued_returns_anywhere returning } -> (Gives_value, List.concat_map (statement counter give Vocabulary.never) (Check.returning_statements returning))
    | Check.Void { id = _; body = Check.Void_returns_anywhere body } -> (Gives_nothing, List.concat_map (statement counter (fun () -> [ Leave ]) Vocabulary.never) body @ [ Leave ])
    | Check.Valued { id = _; body = Check.Valued_returns_at_end { statements = body; gives } } ->
        let body = List.concat_map (statement counter Vocabulary.never Vocabulary.never) body in
        (Gives_value, body @ give gives)
    | Check.Void { id = _; body = Check.Void_returns_at_end body } -> (Gives_nothing, List.concat_map (statement counter Vocabulary.never Vocabulary.never) body @ [ Leave ])
  in
  { index = Check.function_index f; parameters; locals = Check.function_locals f; temporaries = counter.next; gives; body }

let lower ({ Check.functions; main } as checked) =
  let functions = List.map kava_function functions in
  let counter = { next = 0 } in
  let main = List.concat_map (top counter) main in
  { globals = Check.main_globals checked; functions; main_locals = Check.main_locals checked; main_temporaries = counter.next;
    arrays = List.length (Check.main_arrays checked);
    main;
  }

let text s =
  if s = "" then "''"
  else
    let out = Buffer.create (String.length s + 8) in
    let quoted = ref false in
    String.iter
      (fun ch ->
        let code = Char.code ch in
        if code >= 32 && code < 127 then (
          if not !quoted then (
            Buffer.add_char out '\'';
            quoted := true);
          if ch = '\'' then Buffer.add_string out "''" else Buffer.add_char out ch)
        else (
          if !quoted then (
            Buffer.add_char out '\'';
            quoted := false);
          Buffer.add_string out (Printf.sprintf "#%d" code)))
      s;
    if !quoted then Buffer.add_char out '\'';
    Buffer.contents out

let bits b = Printf.sprintf "Int64($%016LX)" b
let slot_name = function Local k -> Printf.sprintf "l%d" k | Global k -> Printf.sprintf "g%d" k | Temporary k -> Printf.sprintf "t%d" k
let value_text = function Slot s -> slot_name s | Bits b -> bits b
let func_name k = Printf.sprintf "f%d" k
let trap_arguments trap = [ text (Vocabulary.trap_text trap); string_of_int (Vocabulary.trap_status trap) ]
let call name arguments = name ^ "(" ^ String.concat ", " arguments ^ ")"

let operator_name : type k. k Vocabulary.operator -> string = function
  | Vocabulary.Add -> "Add"
  | Vocabulary.Subtract -> "Subtract"
  | Vocabulary.Multiply -> "Multiply"
  | Vocabulary.Divide -> "Divide"
  | Vocabulary.Remainder -> "Remainder"

let signedness_name integer = match Vocabulary.signedness integer with Vocabulary.Signed -> "signed" | Vocabulary.Unsigned -> "unsigned"
let number_name = function Vocabulary.Some_scalar (Vocabulary.Integer_scalar integer) -> signedness_name integer | Vocabulary.Some_scalar Vocabulary.F64_scalar -> "f64"

let computed_text = function
  | Copy v -> value_text v
  | Integer_arithmetic { operation; integer; left; right } -> (
      let name = operator_name operation in
      let operands = [ value_text left; value_text right ] in
      let overflow = trap_arguments (Vocabulary.Overflow integer) in
      let by_zero = trap_arguments Vocabulary.Division_by_zero in
      match operation with
      | Vocabulary.Add | Vocabulary.Subtract | Vocabulary.Multiply -> (
          match integer with
          | Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 ->
              call (name ^ "_narrow")
                (operands @ [ bits (Vocabulary.value_bits (Vocabulary.least integer)); bits (Vocabulary.value_bits (Vocabulary.largest integer)) ] @ overflow)
          | Vocabulary.I64 -> call (name ^ "_i64") (operands @ overflow)
          | Vocabulary.U64 -> call (name ^ "_u64") (operands @ overflow))
      | Vocabulary.Divide -> (
          match Vocabulary.signedness integer with
          | Vocabulary.Signed -> call "Divide_signed" (operands @ [ bits (Vocabulary.value_bits (Vocabulary.least integer)) ] @ overflow @ by_zero)
          | Vocabulary.Unsigned -> call "Divide_unsigned" (operands @ by_zero))
      | Vocabulary.Remainder -> call (name ^ "_" ^ signedness_name integer) (operands @ by_zero))
  | Call { func; arguments } -> call (func_name func) (List.map value_text arguments)
  | Index { reference; index } -> call "Index" ([ value_text reference; value_text index ] @ trap_arguments Vocabulary.Index_out_of_bounds)
  | Length reference -> call "Length" [ value_text reference ]
  | F64_arithmetic { operation; left; right } -> call (operator_name operation ^ "_f64") [ value_text left; value_text right ]
  | F64_negate value -> call "Negate_f64" [ value_text value ]
  | To_f64 { integer; value } -> call ("To_f64_" ^ signedness_name integer) [ value_text value ]
  | Rounded_to_i64 { rounding; value } ->
      call (match rounding with Vocabulary.Ties_to_even -> "Round_to_i64" | Vocabulary.Toward_zero -> "Truncate_to_i64") ([ value_text value ] @ trap_arguments Vocabulary.No_i64)
  | Sqrt value -> call "Sqrt_f64" [ value_text value ]

let relation_name = function
  | Vocabulary.Less -> "Less"
  | Vocabulary.Less_equal -> "Less_equal"
  | Vocabulary.Greater -> "Greater"
  | Vocabulary.Greater_equal -> "Greater_equal"
  | Vocabulary.Equal -> "Equal"
  | Vocabulary.Not_equal -> "Not_equal"

let condition_text { number; relation; left; right } =
  let operands = [ value_text left; value_text right ] in
  let kind =
    match (relation, number) with
    | (Vocabulary.Equal | Vocabulary.Not_equal), Vocabulary.Some_scalar (Vocabulary.Integer_scalar _) -> "integer"
    | (Vocabulary.Less | Vocabulary.Less_equal | Vocabulary.Greater | Vocabulary.Greater_equal), Vocabulary.Some_scalar (Vocabulary.Integer_scalar _) | (Vocabulary.Less | Vocabulary.Less_equal | Vocabulary.Greater | Vocabulary.Greater_equal | Vocabulary.Equal | Vocabulary.Not_equal), Vocabulary.Some_scalar Vocabulary.F64_scalar -> number_name number
  in
  call (relation_name relation ^ "_" ^ kind) operands

let rec statement_lines indent s =
  let line text = [ indent ^ text ] in
  let block statements = List.concat_map (statement_lines (indent ^ "  ")) statements in
  match s with
  | Set { slot; computed } -> line (slot_name slot ^ " := " ^ computed_text computed ^ ";")
  | If { condition; chosen; otherwise } ->
      line ("if " ^ condition_text condition ^ " then begin") @ block chosen @ line "end else begin" @ block otherwise @ line "end;"
  | While { test; condition; body } ->
      line "while True do begin" @ block test
      @ line ("  if not (" ^ condition_text condition ^ ") then Break;")
      @ block body @ line "end;"
  | Print { number; ending; value } ->
      let name = match ending with Vocabulary.Newline -> "_newline" | Vocabulary.Same_line -> "" in
      line (call ("Print_" ^ number_name number ^ name) [ value_text value ] ^ ";")
  | Fail_unless { at; condition } ->
      let shown value = line ("  " ^ call ("Diagnostic_" ^ number_name condition.number) [ value_text value ] ^ ";") in
      let piece = function
        | Vocabulary.Text t -> line ("  " ^ call "Diagnostic_text" [ text t ] ^ ";")
        | Vocabulary.Got -> shown condition.left
        | Vocabulary.Expected -> shown condition.right
      in
      line ("if not (" ^ condition_text condition ^ ") then begin")
      @ List.concat_map piece (Vocabulary.expect_message at condition.relation)
      @ line ("  " ^ call "Diagnostic_end" [ string_of_int Vocabulary.failure_status ] ^ ";")
      @ line "end;"
  | Draw_line { x1; y1; x2; y2 } ->
      let print name value = line (call name [ value_text value ] ^ ";") in
      let between = line (call "Print_text" [ text Vocabulary.line_between ] ^ ";") in
      line (call "Print_text" [ text Vocabulary.line_start ] ^ ";")
      @ print "Print_f64" x1 @ between @ print "Print_f64" y1 @ between @ print "Print_f64" x2 @ between
      @ print "Print_f64_newline" y2
  | Run { func; arguments } -> line (call (func_name func) (List.map value_text arguments) ^ ";")
  | Make_array { global; kind; elements } ->
      line
        (call "Make_array"
           ([ string_of_int global; string_of_int kind; "[" ^ String.concat ", " (List.map value_text elements) ^ "]" ] @ trap_arguments Vocabulary.Out_of_memory)
        ^ ";")
  | Assign_index { reference; index; value } ->
      line (call "Assign_index" ([ value_text reference; value_text index; value_text value ] @ trap_arguments Vocabulary.Index_out_of_bounds) ^ ";")
  | Push { reference; value } -> line (call "Push" ([ value_text reference; value_text value ] @ trap_arguments Vocabulary.Out_of_memory) ^ ";")
  | Give v -> line "Leave_call;" @ line ("Result := " ^ value_text v ^ ";") @ line "Exit;"
  | Leave -> line "Leave_call;" @ line "Exit;"
  | Break -> line "Break;"
  | Continue -> line "Continue;"

let declarations names = match names with [] -> [] | _ -> "var" :: List.map (fun name -> "  " ^ name ^ ": Int64;") names
let names prefix first count = List.init (count - first) (fun k -> prefix ^ string_of_int (first + k))

let heading { index; parameters; locals = _; temporaries = _; gives; body = _ } =
  let parameters =
    match parameters with 0 -> "()" | _ -> "(" ^ String.concat "; " (List.map (fun l -> l ^ ": Int64") (names "l" 0 parameters)) ^ ")"
  in
  match gives with
  | Gives_value -> "function " ^ func_name index ^ parameters ^ ": Int64;"
  | Gives_nothing -> "procedure " ^ func_name index ^ parameters ^ ";"

let encode { globals; functions; main_locals; main_temporaries; arrays; main } =
  let definition f =
    [ heading f ]
    @ declarations (names "l" f.parameters f.locals @ names "t" 0 f.temporaries)
    @ [ "begin"; "  " ^ call "Enter_call" ([ string_of_int Vocabulary.depth_limit ] @ trap_arguments Vocabulary.Call_too_deep) ^ ";" ]
    @ List.concat_map (statement_lines "  ") f.body
    @ [ "end;"; "" ]
  in
  String.concat "\n"
    ([ "program kava_program;"; "{$mode objfpc}{$H+}{$Q-}{$R-}"; "uses kava_runtime;"; "" ]
    @ declarations (names "g" 0 globals)
    @ List.map (fun f -> heading f ^ " forward;") functions
    @ [ "" ]
    @ List.concat_map definition functions
    @ declarations (names "l" 0 main_locals @ names "t" 0 main_temporaries)
    @ [ "begin";
        "  " ^ call "Size_array_table" ([ string_of_int arrays; string_of_int Vocabulary.heap_budget_bytes ] @ trap_arguments Vocabulary.Machine_out_of_memory) ^ ";";
        "  " ^ call "Size_f64_limbs" [ string_of_int Vocabulary.limbs_of_any_f64 ] ^ ";" ]
    @ List.concat_map (statement_lines "  ") main
    @ [ "end."; "" ])

let run checked = encode (lower checked)
