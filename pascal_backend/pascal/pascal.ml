type slot = Local of int | Global of int | Temporary of int
type value = Slot of slot | Bits of Int64.t
type number = Integer_number of Check.integer | F64_number

type computed =
  | Copy of value
  | Integer_arithmetic of { operation : Check.integer_valued Check.operator; integer : Check.integer; left : value; right : value }
  | Call of { func : int; arguments : value list }
  | Index of { reference : value; index : value }
  | Length of value
  | F64_arithmetic of { operation : Check.f64_valued Check.operator; left : value; right : value }
  | F64_negate of value
  | To_f64 of { integer : Check.integer; value : value }
  | Rounded_to_i64 of value
  | Sqrt of value

type condition = { number : number; relation : Check.relation; left : value; right : value }

type statement =
  | Set of { slot : slot; computed : computed }
  | If of { condition : condition; chosen : statement list; otherwise : statement list }
  | While of { test : statement list; condition : condition; body : statement list }
  | Print of { number : number; ending : Check.ending; value : value }
  | Draw_line of { x1 : value; y1 : value; x2 : value; y2 : value }
  | Fail_unless of { at : Check.position; condition : condition }
  | Run of { func : int; arguments : value list }
  | Make_array of { global : int; elements : value list }
  | Assign_index of { reference : value; index : value; value : value }
  | Push of { reference : value; value : value }
  | Give of value
  | Leave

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

let temporary counter =
  let k = counter.next in
  counter.next <- k + 1;
  Temporary k

let integer_of : Check.integer_valued Check.scalar -> Check.integer = function Check.Integer_scalar integer -> integer

let number_of : type k. k Check.scalar -> number = function
  | Check.Integer_scalar integer -> Integer_number integer
  | Check.F64_scalar -> F64_number

let binary : type k. k Check.operator -> k Check.scalar -> value -> value -> computed =
 fun operator scalar left right ->
  match scalar with
  | Check.F64_scalar -> F64_arithmetic { operation = operator; left; right }
  | Check.Integer_scalar integer -> Integer_arithmetic { operation = operator; integer; left; right }

let into counter before computed =
  let slot = temporary counter in
  (before @ [ Set { slot; computed } ], Slot slot)

let left_to_right lower items =
  List.fold_left
    (fun (before, values) item ->
      let more, value = lower item in
      (before @ more, values @ [ value ]))
    ([], []) items

let reference = function
  | Check.Local_held local -> Slot (Local (Check.Array_local.index local))
  | Check.Global_held global -> Bits (Int64.of_int (Check.Array_global.index global))

let rec operand : type k. temporaries -> k Check.operand -> statement list * value =
 fun counter -> function
  | Check.Constant value -> ([], Bits (Check.value_bits value))
  | Check.F64_constant f -> ([], Bits (Check.F64.bits f))
  | Check.Sqrt argument ->
      let before, value = expr counter argument in
      into counter before (Sqrt value)
  | Check.To_f64 argument ->
      let before, value = expr counter argument in
      into counter before (To_f64 { integer = integer_of (Check.expr_scalar argument); value })
  | Check.Rounded_to_i64 argument ->
      let before, value = expr counter argument in
      into counter before (Rounded_to_i64 value)
  | Check.Read local -> ([], Slot (Local (Check.Local.index local)))
  | Check.Read_global global -> ([], Slot (Global (Check.Global.index global)))
  | Check.Call { func; arguments } ->
      let before, values = argument_values counter arguments in
      into counter before (Call { func = Check.Func.index func; arguments = values })
  | Check.Index { held; index } ->
      let before, i = arithmetic counter index in
      into counter before (Index { reference = reference held; index = i })
  | Check.Index_proved proof ->
      into counter [] (Index { reference = reference (Check.Proof.held proof); index = Slot (Local (Check.Local.index (Check.Proof.counter proof))) })
  | Check.Length held -> into counter [] (Length (reference held))
  | Check.Widened { argument; wider = _ } -> expr counter argument
  | Check.Negate negated ->
      let before, value = arithmetic counter negated in
      into counter before
        (match Check.arithmetic_scalar negated with
        | Check.Integer_scalar integer -> Integer_arithmetic { operation = Check.Subtract; integer; left = Bits 0L; right = value }
        | Check.F64_scalar -> F64_negate value)
  | Check.Chosen { condition; chosen; otherwise } -> expr counter (Check.Choose { condition; chosen; otherwise })

and argument_values counter arguments =
  left_to_right
    (function Check.Scalar_argument e -> expr counter e | Check.Array_argument chosen -> array_expr counter chosen)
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

and choice counter condition chosen otherwise =
  let before, condition = comparison counter condition in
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
        { number = number_of (Check.arithmetic_scalar left); relation; left = l; right = r } )

let assigned counter slot value =
  let before, v = expr counter value in
  before @ [ Set { slot; computed = Copy v } ]

let rec step counter returning = function
  | Check.Print { ending; value } ->
      let number = number_of (Check.expr_scalar value) in
      let before, v = expr counter value in
      before @ [ Print { number; ending; value = v } ]
  | Check.Draw_line { x1; y1; x2; y2 } ->
      let before_x1, x1 = expr counter x1 in
      let before_y1, y1 = expr counter y1 in
      let before_x2, x2 = expr counter x2 in
      let before_y2, y2 = expr counter y2 in
      before_x1 @ before_y1 @ before_x2 @ before_y2 @ [ Draw_line { x1; y1; x2; y2 } ]
  | Check.Assign { local; value } -> assigned counter (Local (Check.Local.index local)) value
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
              index = Slot (Local (Check.Local.index (Check.Proof.counter proof)));
              value = v;
            } ]
  | Check.Push { held; value } ->
      let before, v = expr counter value in
      before @ [ Push { reference = reference held; value = v } ]
  | Check.Expect { at; relation; actual; expected } ->
      let number = number_of (Check.arithmetic_scalar actual) in
      let before_actual, a = arithmetic counter actual in
      let before_expected, e = arithmetic counter expected in
      before_actual @ before_expected @ [ Fail_unless { at; condition = { number; relation; left = a; right = e } } ]
  | Check.If { condition; chosen; otherwise } ->
      let before, condition = comparison counter condition in
      before
      @ [ If
            {
              condition;
              chosen = List.concat_map (step counter returning) chosen;
              otherwise = List.concat_map (step counter returning) otherwise;
            } ]
  | Check.Run { func; arguments } ->
      let before, values = argument_values counter arguments in
      before @ [ Run { func = Check.Func.index func; arguments = values } ]
  | Check.Return r -> returning r

let looped counter returning = function
  | Check.Bind_each (Check.Store { local; init }) -> assigned counter (Local (Check.Local.index local)) init
  | Check.Each s -> step counter returning s

let statement counter returning = function
  | Check.Bind (Check.Store { local; init }) -> assigned counter (Local (Check.Local.index local)) init
  | Check.Step s -> step counter returning s
  | Check.While { condition; body } ->
      let test, condition = comparison counter condition in
      [ While { test; condition; body = List.concat_map (looped counter returning) body } ]
  | Check.Range { counter = c; limit; lo; hi; body; lengths = _; guard = _ } ->
      let integer = integer_of (Check.arithmetic_scalar lo) in
      let c = Local (Check.Local.index c) in
      let limit = Local (Check.Local.index limit) in
      let before_lo, l = arithmetic counter lo in
      let before_hi, h = arithmetic counter hi in
      let body = List.concat_map (looped counter returning) body in
      let step = Set { slot = c; computed = Integer_arithmetic { operation = Check.Add; integer; left = Slot c; right = Bits 1L } } in
      before_lo @ [ Set { slot = c; computed = Copy l } ] @ before_hi @ [ Set { slot = limit; computed = Copy h } ]
      @ [ While { test = []; condition = { number = Integer_number integer; relation = Check.Less; left = Slot c; right = Slot limit }; body = body @ [ step ] } ]

let never (n : Check.nothing) = match n with _ -> .

let top counter = function
  | Check.Set_global { global; init } -> assigned counter (Global (Check.Global.index global)) init
  | Check.Set_array_global { global; elements } ->
      let before, values = left_to_right (expr counter) elements in
      before @ [ Make_array { global = Check.Array_global.index global; elements = values } ]
  | Check.Statement s -> statement counter never s

let kava_function f =
  let counter = { next = 0 } in
  let parameters = List.length (Check.function_parameters f) in
  let gives, body =
    match f with
    | Check.Valued { id = _; body } ->
        let give value =
          let before, v = expr counter value in
          before @ [ Give v ]
        in
        (Gives_value, List.concat_map (statement counter give) body)
    | Check.Void { id = _; body } -> (Gives_nothing, List.concat_map (statement counter (fun () -> [ Leave ])) body @ [ Leave ])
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
let trap_arguments trap = [ text (Check.trap_text trap); string_of_int (Check.trap_status trap) ]
let call name arguments = name ^ "(" ^ String.concat ", " arguments ^ ")"

let operator_name : type k. k Check.operator -> string = function
  | Check.Add -> "Add"
  | Check.Subtract -> "Subtract"
  | Check.Multiply -> "Multiply"
  | Check.Divide -> "Divide"
  | Check.Remainder -> "Remainder"

let signedness_name integer = match Check.signedness integer with Check.Signed -> "signed" | Check.Unsigned -> "unsigned"
let number_name = function Integer_number integer -> signedness_name integer | F64_number -> "f64"

let computed_text = function
  | Copy v -> value_text v
  | Integer_arithmetic { operation; integer; left; right } -> (
      let name = operator_name operation in
      let operands = [ value_text left; value_text right ] in
      let overflow = trap_arguments (Check.Overflow integer) in
      let by_zero = trap_arguments Check.Division_by_zero in
      match operation with
      | Check.Add | Check.Subtract | Check.Multiply -> (
          match integer with
          | Check.U8 | Check.U32 | Check.I32 ->
              call (name ^ "_narrow")
                (operands @ [ bits (Check.value_bits (Check.least integer)); bits (Check.value_bits (Check.largest integer)) ] @ overflow)
          | Check.I64 -> call (name ^ "_i64") (operands @ overflow)
          | Check.U64 -> call (name ^ "_u64") (operands @ overflow))
      | Check.Divide -> (
          match Check.signedness integer with
          | Check.Signed -> call "Divide_signed" (operands @ [ bits (Check.value_bits (Check.least integer)) ] @ overflow @ by_zero)
          | Check.Unsigned -> call "Divide_unsigned" (operands @ by_zero))
      | Check.Remainder -> call (name ^ "_" ^ signedness_name integer) (operands @ by_zero))
  | Call { func; arguments } -> call (func_name func) (List.map value_text arguments)
  | Index { reference; index } -> call "Index" ([ value_text reference; value_text index ] @ trap_arguments Check.Index_out_of_bounds)
  | Length reference -> call "Length" [ value_text reference ]
  | F64_arithmetic { operation; left; right } -> call (operator_name operation ^ "_f64") [ value_text left; value_text right ]
  | F64_negate value -> call "Negate_f64" [ value_text value ]
  | To_f64 { integer; value } -> call ("To_f64_" ^ signedness_name integer) [ value_text value ]
  | Rounded_to_i64 value -> call "Round_to_i64" ([ value_text value ] @ trap_arguments Check.No_nearest_i64)
  | Sqrt value -> call "Sqrt_f64" [ value_text value ]

let relation_name = function
  | Check.Less -> "Less"
  | Check.Less_equal -> "Less_equal"
  | Check.Greater -> "Greater"
  | Check.Greater_equal -> "Greater_equal"
  | Check.Equal -> "Equal"
  | Check.Not_equal -> "Not_equal"

let condition_text { number; relation; left; right } =
  let operands = [ value_text left; value_text right ] in
  let kind =
    match (relation, number) with
    | (Check.Equal | Check.Not_equal), Integer_number _ -> "integer"
    | (Check.Less | Check.Less_equal | Check.Greater | Check.Greater_equal), Integer_number _ | (Check.Less | Check.Less_equal | Check.Greater | Check.Greater_equal | Check.Equal | Check.Not_equal), F64_number -> number_name number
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
      let name = match ending with Check.Newline -> "_newline" | Check.Same_line -> "" in
      line (call ("Print_" ^ number_name number ^ name) [ value_text value ] ^ ";")
  | Fail_unless { at; condition } ->
      let shown value = line ("  " ^ call ("Diagnostic_" ^ number_name condition.number) [ value_text value ] ^ ";") in
      let piece = function
        | Check.Text t -> line ("  " ^ call "Diagnostic_text" [ text t ] ^ ";")
        | Check.Got -> shown condition.left
        | Check.Expected -> shown condition.right
      in
      line ("if not (" ^ condition_text condition ^ ") then begin")
      @ List.concat_map piece (Check.expect_message at condition.relation)
      @ line ("  " ^ call "Diagnostic_end" [ string_of_int Check.failure_status ] ^ ";")
      @ line "end;"
  | Draw_line { x1; y1; x2; y2 } ->
      let print name value = line (call name [ value_text value ] ^ ";") in
      let between = line (call "Print_text" [ text Check.line_between ] ^ ";") in
      line (call "Print_text" [ text Check.line_start ] ^ ";")
      @ print "Print_f64" x1 @ between @ print "Print_f64" y1 @ between @ print "Print_f64" x2 @ between
      @ print "Print_f64_newline" y2
  | Run { func; arguments } -> line (call (func_name func) (List.map value_text arguments) ^ ";")
  | Make_array { global; elements } ->
      line
        (call "Make_array"
           ([ string_of_int global; "[" ^ String.concat ", " (List.map value_text elements) ^ "]" ] @ trap_arguments Check.Out_of_memory)
        ^ ";")
  | Assign_index { reference; index; value } ->
      line (call "Assign_index" ([ value_text reference; value_text index; value_text value ] @ trap_arguments Check.Index_out_of_bounds) ^ ";")
  | Push { reference; value } -> line (call "Push" ([ value_text reference; value_text value ] @ trap_arguments Check.Out_of_memory) ^ ";")
  | Give v -> line "Leave_call;" @ line ("Result := " ^ value_text v ^ ";") @ line "Exit;"
  | Leave -> line "Leave_call;" @ line "Exit;"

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
    @ [ "begin"; "  " ^ call "Enter_call" ([ string_of_int Check.depth_limit ] @ trap_arguments Check.Call_too_deep) ^ ";" ]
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
    @ [ "begin"; "  " ^ call "Size_array_table" [ string_of_int arrays ] ^ ";" ]
    @ List.concat_map (statement_lines "  ") main
    @ [ "end."; "" ])

let run checked = encode (lower checked)
