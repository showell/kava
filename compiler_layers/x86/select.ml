open Machine

type selection = {
  mutable next_virtual : int;
  mutable next_label : int;
  integers : (int, virtual_register) Hashtbl.t;
  floats : (int, float_virtual) Hashtbl.t;
  known : (int, known) Hashtbl.t;
  code : (virtual_register, float_virtual) builder;
}

type _ held_in = In_integer : virtual_register -> Vocabulary.integer_valued held_in | In_float : float_virtual -> Vocabulary.f64_valued held_in

let selection () =
  { next_virtual = 0; next_label = 0; integers = Hashtbl.create 64; floats = Hashtbl.create 16; known = Hashtbl.create 16; code = builder () }

let put s i = added s.code i
let puts s instrs = List.iter (put s) instrs
let mark s l = marked s.code l
let steps s list = List.iter (function Op i -> put s i | Mark l -> mark s l) list
let selected s = built s.code

let label s =
  let k = s.next_label in
  s.next_label <- k + 1;
  k

let fresh s =
  let k = s.next_virtual in
  s.next_virtual <- k + 1;
  k

let fresh_integer s = Virtual (Integer_temporary (fresh s))
let fresh_float s = Float_temporary (fresh s)

let temporary s index =
  match Hashtbl.find_opt s.integers index with
  | Some r -> r
  | None ->
      let r = fresh_integer s in
      Hashtbl.replace s.integers index r;
      r

let float_temporary s index =
  match Hashtbl.find_opt s.floats index with
  | Some x -> x
  | None ->
      let x = fresh_float s in
      Hashtbl.replace s.floats index x;
      x

let alias s index r = Hashtbl.replace s.integers index r

let loaded s into index = match Hashtbl.find_opt s.known index with Some made -> put s (made_into into made) | None -> put s (Mov (into, temporary s index))
let same_as s index from =
  alias s index (temporary s from);
  Option.iter (Hashtbl.replace s.known index) (Hashtbl.find_opt s.known from)
let rax = Fixed Fixed_rax
let rcx = Fixed Fixed_rcx
let rdx = Fixed Fixed_rdx
let stack_offset count k = 8 * (count - 1 - k)
let text_written stream text = [ Lea_message (rax, text); Mov_imm (rdx, Int64.of_int (String.length text)); Call (Routine (Write_text stream)) ]
let integer_of : Vocabulary.integer_valued Vocabulary.scalar -> Vocabulary.integer = function Vocabulary.Integer_scalar integer -> integer

let held_in : type k. selection -> k Lower.Value.t -> k held_in =
 fun s v ->
  match Lower.Value.scalar v with
  | Vocabulary.Integer_scalar _ -> In_integer (temporary s (Lower.Value.index v))
  | Vocabulary.F64_scalar -> In_float (float_temporary s (Lower.Value.index v))

let var_in : type k. k Lower.Var.t -> k held_in =
 fun v ->
  match Lower.Var.scalar v with
  | Vocabulary.Integer_scalar _ -> In_integer (Virtual (Integer_variable (Lower.Var.index v)))
  | Vocabulary.F64_scalar -> In_float (Float_variable (Lower.Var.index v))

let integer s (v : Vocabulary.integer_valued Lower.Value.t) = match held_in s v with In_integer r -> r
let float s (v : Vocabulary.f64_valued Lower.Value.t) = match held_in s v with In_float x -> x
let header s h = temporary s (Lower.Header.index h)
let elements s e = temporary s (Lower.Elements.index e)
let bounded s b = temporary s (Lower.Bounded.index b)

let moved_into : type k. selection -> k held_in -> k held_in -> unit =
 fun s into from -> match (into, from) with In_integer d, In_integer f -> put s (Mov (d, f)) | In_float d, In_float f -> put s (Movsd (d, f))

let moved_from : type k. selection -> k held_in -> k Lower.Value.t -> unit =
 fun s into from -> match into with In_integer d -> loaded s d (Lower.Value.index from) | In_float d -> put s (Movsd (d, float s from))

let into_rax : type k. selection -> k Lower.Value.t -> unit =
 fun s v ->
  match Lower.Value.scalar v with
  | Vocabulary.Integer_scalar _ -> loaded s rax (Lower.Value.index v)
  | Vocabulary.F64_scalar -> put s (Movq_from_xmm (rax, float s v))

let from_rax : type k. selection -> k held_in -> unit =
 fun s found -> match found with In_integer r -> put s (Mov (r, rax)) | In_float x -> put s (Movq_to_xmm (x, rax))

let negated = function
  | Vocabulary.Less -> Vocabulary.Greater_equal
  | Vocabulary.Less_equal -> Vocabulary.Greater
  | Vocabulary.Greater -> Vocabulary.Less_equal
  | Vocabulary.Greater_equal -> Vocabulary.Less
  | Vocabulary.Equal -> Vocabulary.Not_equal
  | Vocabulary.Not_equal -> Vocabulary.Equal

let holding integer relation =
  match (Vocabulary.signedness integer, relation) with
  | (Vocabulary.Signed | Vocabulary.Unsigned), Vocabulary.Equal -> Equal
  | (Vocabulary.Signed | Vocabulary.Unsigned), Vocabulary.Not_equal -> Not_zero
  | Vocabulary.Signed, Vocabulary.Less -> Less
  | Vocabulary.Unsigned, Vocabulary.Less -> Below
  | Vocabulary.Signed, Vocabulary.Less_equal -> Less_or_equal
  | Vocabulary.Unsigned, Vocabulary.Less_equal -> Below_or_equal
  | Vocabulary.Signed, Vocabulary.Greater -> Greater
  | Vocabulary.Unsigned, Vocabulary.Greater -> Above
  | Vocabulary.Signed, Vocabulary.Greater_equal -> Greater_or_equal
  | Vocabulary.Unsigned, Vocabulary.Greater_equal -> Above_or_equal

let constant_bits s index = match Hashtbl.find_opt s.known index with Some (Constant bits) -> Some bits | Some (Inline_elements _) | None -> None
let immediate s v = Option.bind (constant_bits s (Lower.Value.index v)) Imm32.of_bits

let element_index s at =
  match Option.bind (constant_bits s (Lower.Bounded.index at)) Element_constant.of_bits with Some k -> By_constant k | None -> By_register (bounded s at)

let element_address s found at =
  let index = element_index s at in
  match (Hashtbl.find_opt s.known (Lower.Elements.index found), index) with
  | Some (Inline_elements array), By_constant at -> Static { array; at }
  | (Some (Inline_elements _ | Constant _) | None), (By_constant _ | By_register _) -> Indexed { elements = elements s found; index }

let compared s left right =
  let l = integer s left in
  match immediate s right with Some n -> put s (Cmp_imm (l, n)) | None -> put s (Cmp (l, integer s right))

let f64_jump s relation l r target =
  match relation with
  | Vocabulary.Greater -> puts s [ Ucomisd (l, r); Jump (Above, target) ]
  | Vocabulary.Greater_equal -> puts s [ Ucomisd (l, r); Jump (Above_or_equal, target) ]
  | Vocabulary.Less -> puts s [ Ucomisd (r, l); Jump (Above, target) ]
  | Vocabulary.Less_equal -> puts s [ Ucomisd (r, l); Jump (Above_or_equal, target) ]
  | Vocabulary.Equal -> puts s [ Ucomisd (l, r); Jump_equality (Ordered_equal, target) ]
  | Vocabulary.Not_equal -> puts s [ Ucomisd (l, r); Jump_equality (Unordered_or_unequal, target) ]

type integer_code = In_place of (virtual_register -> selected list) | Through_rax of selected_step list

let narrowed integer on =
  let overflow = Vocabulary.Overflow integer in
  [ Mov_imm (rdx, Vocabulary.value_bits (Vocabulary.largest integer)); Cmp (on, rdx); Trap_if (Greater, overflow);
    Mov_imm (rdx, Vocabulary.value_bits (Vocabulary.least integer)); Cmp (on, rdx); Trap_if (Less, overflow) ]

let u8_checked t = [ Cmp_imm (t, imm 255); Trap_if (Above, Vocabulary.Overflow Vocabulary.U8) ]

let subtracted integer t r =
  let overflow = Vocabulary.Overflow integer in
  match integer with
  | Vocabulary.I64 -> [ Sub (t, r); Trap_if (Overflow, overflow) ]
  | Vocabulary.I32 -> Sub (t, r) :: narrowed integer t
  | Vocabulary.U8 -> Sub (t, r) :: u8_checked t
  | Vocabulary.U32 -> [ Sub32 (t, r); Trap_if (Below, overflow) ]
  | Vocabulary.U64 -> [ Sub (t, r); Trap_if (Below, overflow) ]

let integer_code k integer operator t =
  let overflow = Vocabulary.Overflow integer in
  let nonzero = [ Test (rcx, rcx); Trap_if (Equal, Vocabulary.Division_by_zero) ] in
  let signed_divide by_minus_one machine =
    ops (nonzero @ [ Cmp_imm (rcx, imm (-1)); Jump (Not_zero, Divides k) ] @ by_minus_one @ [ Jump (Always, Divided k) ])
    @ marking (Divides k) ([ Cqo; Idiv rcx ] @ machine)
    @ [ Mark (Divided k) ]
  in
  match (integer, operator) with
  | Vocabulary.I64, Vocabulary.Add -> In_place (fun r -> [ Add (t, r); Trap_if (Overflow, overflow) ])
  | Vocabulary.I64, Vocabulary.Multiply -> In_place (fun r -> [ Imul (t, r); Trap_if (Overflow, overflow) ])
  | (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.U64 | Vocabulary.I64), Vocabulary.Subtract -> In_place (subtracted integer t)
  | Vocabulary.I32, Vocabulary.Add -> In_place (fun r -> Add (t, r) :: narrowed integer t)
  | Vocabulary.I32, Vocabulary.Multiply -> In_place (fun r -> Imul (t, r) :: narrowed integer t)
  | Vocabulary.U8, Vocabulary.Add -> In_place (fun r -> Add (t, r) :: u8_checked t)
  | Vocabulary.U8, Vocabulary.Multiply -> In_place (fun r -> Imul (t, r) :: u8_checked t)
  | Vocabulary.U32, Vocabulary.Add -> In_place (fun r -> [ Add32 (t, r); Trap_if (Below, overflow) ])
  | Vocabulary.U64, Vocabulary.Add -> In_place (fun r -> [ Add (t, r); Trap_if (Below, overflow) ])
  | Vocabulary.U32, Vocabulary.Multiply -> Through_rax (ops [ Mul32 rcx; Trap_if (Overflow, overflow) ])
  | Vocabulary.U64, Vocabulary.Multiply -> Through_rax (ops [ Mul rcx; Trap_if (Overflow, overflow) ])
  | Vocabulary.I64, Vocabulary.Divide -> Through_rax (signed_divide [ Neg rax; Trap_if (Overflow, overflow) ] [])
  | (Vocabulary.I64 | Vocabulary.I32), Vocabulary.Remainder -> Through_rax (signed_divide [ Zero rax ] [ Mov (rax, rdx) ])
  | Vocabulary.I32, Vocabulary.Divide -> Through_rax (signed_divide [ Neg rax ] [] @ ops (narrowed integer rax))
  | (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.U64), Vocabulary.Divide -> Through_rax (ops (nonzero @ [ Zero rdx; Div rcx ]))
  | (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.U64), Vocabulary.Remainder -> Through_rax (ops (nonzero @ [ Zero rdx; Div rcx; Mov (rax, rdx) ]))

let immediate_in_place integer operator t n =
  let overflow = Vocabulary.Overflow integer in
  match (integer, operator) with
  | Vocabulary.I64, Vocabulary.Add -> Some [ Add_imm (t, n); Trap_if (Overflow, overflow) ]
  | Vocabulary.I64, Vocabulary.Subtract -> Some [ Sub_imm (t, n); Trap_if (Overflow, overflow) ]
  | Vocabulary.I64, Vocabulary.Multiply -> Some [ Imul_imm (t, n); Trap_if (Overflow, overflow) ]
  | Vocabulary.I64, (Vocabulary.Divide | Vocabulary.Remainder)
  | (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.U64), (Vocabulary.Add | Vocabulary.Subtract | Vocabulary.Multiply | Vocabulary.Divide | Vocabulary.Remainder) ->
      None

let integer_arithmetic s kind operator t left right =
  match Option.bind (immediate s right) (fun n -> immediate_in_place kind operator t n) with
  | Some code ->
      loaded s t (Lower.Value.index left);
      puts s code
  | None -> (
      match integer_code (label s) kind operator t with
      | In_place code ->
          let r = integer s right in
          loaded s t (Lower.Value.index left);
          puts s (code r)
      | Through_rax code ->
          loaded s rax (Lower.Value.index left);
          loaded s rcx (Lower.Value.index right);
          steps s code;
          put s (Mov (t, rax)))

let f64_binary (operator : Vocabulary.f64_valued Vocabulary.operator) a b =
  match operator with
  | Vocabulary.Add -> Addsd (a, b)
  | Vocabulary.Subtract -> Subsd (a, b)
  | Vocabulary.Multiply -> Mulsd (a, b)
  | Vocabulary.Divide -> Divsd (a, b)

let printer : type k. k Vocabulary.scalar -> channel -> routine =
 fun scalar channel ->
  match scalar with
  | Vocabulary.Integer_scalar integer -> Digits (Vocabulary.signedness integer, channel)
  | Vocabulary.F64_scalar -> Print_f64 channel

let define_known s index made =
  Hashtbl.replace s.known index made;
  put s (made_into (temporary s index) made)

let rec definition s (Lower.Define (defined, operation)) = define s defined operation

and define : type t. selection -> t -> t Lower.operation -> unit =
 fun s defined operation ->
  match operation with
  | Lower.Constant value -> define_known s (Lower.Value.index defined) (Constant (Vocabulary.value_bits value))
  | Lower.F64_constant f -> puts s [ Mov_imm (rax, Vocabulary.F64.bits f); Movq_to_xmm (float s defined, rax) ]
  | Lower.Get var -> moved_into s (held_in s defined) (var_in var)
  | Lower.Read_global global -> (
      let slot = Global (Lower.Global.index global) in
      match held_in s defined with
      | In_integer r -> put s (Load_global (r, slot))
      | In_float x -> puts s [ Load_global (rax, slot); Movq_to_xmm (x, rax) ])
  | Lower.Arithmetic { operator; left; right } -> (
      match held_in s defined with
      | In_integer t -> integer_arithmetic s (integer_of (Lower.Value.scalar left)) operator t left right
      | In_float t -> puts s [ Movsd (t, float s left); f64_binary operator t (float s right) ])
  | Lower.Negate negated -> (
      match held_in s defined with
      | In_integer t ->
          let x = integer s negated in
          puts s (Zero t :: subtracted (integer_of (Lower.Value.scalar negated)) t x)
      | In_float t -> puts s [ Movq_from_xmm (rax, float s negated); Mov_imm (rcx, Int64.min_int); Xor (rax, rcx); Movq_to_xmm (t, rax) ])
  | Lower.Call { func; arguments } ->
      invoke s (Lower.Func.index func) arguments;
      from_rax s (held_in s defined)
  | Lower.Sqrt argument -> put s (Sqrtsd (float s defined, float s argument))
  | Lower.To_f64 argument -> (
      let t = float s defined in
      let a = integer s argument in
      match Lower.Value.scalar argument with
      | Vocabulary.Integer_scalar Vocabulary.U64 ->
          let k = label s in
          puts s
            [ Mov (rax, a); Test (rax, rax); Jump (Not_negative, Unhalved k); Mov (rcx, rax); Shr_imm (rax, 1); And_imm (rcx, imm 1); Or (rax, rcx);
              Cvtsi2sd (t, rax); Addsd (t, t); Jump (Always, Converted k) ];
          mark s (Unhalved k);
          put s (Cvtsi2sd (t, rax));
          mark s (Converted k)
      | Vocabulary.Integer_scalar (Vocabulary.U8 | Vocabulary.U32 | Vocabulary.I32 | Vocabulary.I64) -> put s (Cvtsi2sd (t, a)))
  | Lower.Widened { argument; wider = _ } -> same_as s (Lower.Value.index defined) (Lower.Value.index argument)
  | Lower.Rounded_to_i64 { argument; rounding } ->
      let a = float s argument in
      let r =
        match rounding with
        | Vocabulary.Ties_to_even ->
            let r = fresh_float s in
            put s (Roundsd (r, a));
            r
        | Vocabulary.Toward_zero -> a
      in
      let c = fresh_float s in
      puts s
        [ Mov_imm (rcx, 0x43E0000000000000L); Movq_to_xmm (c, rcx); Ucomisd (c, r); Trap_if (Below_or_equal, Vocabulary.No_i64);
          Mov_imm (rcx, 0xC3E0000000000000L); Movq_to_xmm (c, rcx); Ucomisd (r, c); Trap_if (Below, Vocabulary.No_i64); Cvttsd2si (integer s defined, r) ]
  | Lower.Choose { condition; chosen; otherwise } -> (
      let into = held_in s defined in
      match (into, condition, Lower.constant_given chosen, Lower.constant_given otherwise) with
      | In_integer t, Lower.Compared (Lower.Compare (relation, left, right)), Some chosen_bits, Some otherwise_bits -> (
          match Lower.Value.scalar left with
          | Vocabulary.Integer_scalar integer ->
              compared s left right;
              puts s [ Mov_imm (t, otherwise_bits); Mov_imm (rdx, chosen_bits); Cmov (holding integer relation, t, rdx) ]
          | Vocabulary.F64_scalar -> branches s into condition chosen otherwise)
      | (In_integer _ | In_float _), (Lower.Compared (Lower.Compare _) | Lower.And _ | Lower.Or _ | Lower.Not _), (Some _ | None), (Some _ | None) ->
          branches s into condition chosen otherwise)
  | Lower.Global_header global -> put s (Lea_array (header s defined, Lower.Array_global.index global))
  | Lower.Choose_header { condition; chosen; otherwise } ->
      let t = header s defined in
      let k = label s in
      unless s condition (Otherwise k);
      List.iter (definition s) chosen.computed;
      puts s [ Mov (t, header s chosen.gives); Jump (Always, Joined k) ];
      mark s (Otherwise k);
      List.iter (definition s) otherwise.computed;
      put s (Mov (t, header s otherwise.gives));
      mark s (Joined k)
  | Lower.Length found -> put s (Load_memory (integer s defined, Length_at (header s found)))
  | Lower.Elements_pointer found -> put s (Load_memory (elements s defined, Elements_at (header s found)))
  | Lower.Fixed_elements global -> define_known s (Lower.Elements.index defined) (Inline_elements (Lower.Array_global.index global))
  | Lower.Bounds_checked { index; header = found } ->
      let i = integer s index in
      puts s [ Cmp_memory (i, Length_at (header s found)); Trap_if (Above_or_equal, Vocabulary.Index_out_of_bounds) ];
      same_as s (Lower.Bounded.index defined) (Lower.Value.index index)
  | Lower.Known_in_bounds index -> same_as s (Lower.Bounded.index defined) (Lower.Value.index index)
  | Lower.Element_at { elements = found; at } -> (
      let address = element_address s found at in
      match held_in s defined with
      | In_integer into -> put s (Load_element { into; address; load = scalar_load (Lower.Elements.scalar found) })
      | In_float into -> put s (Load_f64_element { into; address }))
  | Lower.Offset { index; by } ->
      let t = integer s defined in
      loaded s t (Lower.Bounded.index index);
      put s (Add_imm (t, imm (Lower.Small.int by)))

and branches : type k. selection -> k held_in -> Lower.condition -> k Lower.Value.t Lower.giving -> k Lower.Value.t Lower.giving -> unit =
 fun s into condition chosen otherwise ->
  let k = label s in
  unless s condition (Otherwise k);
  List.iter (definition s) chosen.computed;
  moved_from s into chosen.gives;
  put s (Jump (Always, Joined k));
  mark s (Otherwise k);
  List.iter (definition s) otherwise.computed;
  moved_from s into otherwise.gives;
  mark s (Joined k)

and unless s condition target =
  match condition with
  | Lower.Compared (Lower.Compare (relation, left, right)) -> (
      match Lower.Value.scalar left with
      | Vocabulary.Integer_scalar integer ->
          compared s left right;
          put s (Jump (holding integer (negated relation), target))
      | Vocabulary.F64_scalar ->
          let j = label s in
          f64_jump s relation (float s left) (float s right) (Held_true j);
          put s (Jump (Always, target));
          mark s (Held_true j))
  | Lower.And (left, right) ->
      unless s left target;
      List.iter (definition s) right.Lower.computed;
      unless s right.Lower.gives target
  | Lower.Or (left, right) ->
      let j = label s in
      jumps_if s left (Held_true j);
      List.iter (definition s) right.Lower.computed;
      unless s right.Lower.gives target;
      mark s (Held_true j)
  | Lower.Not negated -> jumps_if s negated target

and jumps_if s condition target =
  match condition with
  | Lower.Compared (Lower.Compare (relation, left, right)) -> (
      match Lower.Value.scalar left with
      | Vocabulary.Integer_scalar integer ->
          compared s left right;
          put s (Jump (holding integer relation, target))
      | Vocabulary.F64_scalar -> f64_jump s relation (float s left) (float s right) target)
  | Lower.And (left, right) ->
      let j = label s in
      unless s left (Held_false j);
      List.iter (definition s) right.Lower.computed;
      jumps_if s right.Lower.gives target;
      mark s (Held_false j)
  | Lower.Or (left, right) ->
      jumps_if s left target;
      List.iter (definition s) right.Lower.computed;
      jumps_if s right.Lower.gives target
  | Lower.Not negated -> unless s negated target

and invoke s index arguments =
  List.iter
    (function
      | Lower.Scalar_argument v -> (
          match held_in s v with In_integer r -> put s (Push r) | In_float x -> puts s [ Movq_from_xmm (rax, x); Push rax ])
      | Lower.Array_argument h -> put s (Push (header s h)))
    arguments;
  put s (Call (Defined index));
  match arguments with [] -> () | _ :: _ -> put s (Shrink_stack (Stack_bytes.of_int (8 * List.length arguments)))

let rec statement : type r j. selection -> (selection -> r -> unit) -> (j -> unit) -> (r, j) Lower.statement -> unit =
 fun s returned jumped found ->
  match found with
  | Lower.Compute d -> definition s d
  | Lower.Set (var, value) -> moved_from s (var_in var) value
  | Lower.Set_element { elements = found; at; value } -> (
      let address = element_address s found at in
      match held_in s value with
      | In_integer from -> put s (Store_element { address; from; width = scalar_width (Lower.Elements.scalar found) })
      | In_float from -> put s (Store_f64_element { address; from }))
  | Lower.Push { header = found; value } ->
      into_rax s value;
      puts s [ Mov (rdx, header s found); Call (Routine (Array_push (scalar_width (Lower.Header.scalar found)))) ]
  | Lower.Print { ending; value } ->
      into_rax s value;
      put s (Call (Routine (printer (Lower.Value.scalar value) (Out ending))))
  | Lower.Draw_line { x1; y1; x2; y2 } ->
      let pushed = [ x1; y1; x2; y2 ] in
      List.iter (fun v -> puts s [ Movq_from_xmm (rax, float s v); Push rax ]) pushed;
      let shown k ending = [ Load_stack (rax, stack_offset (List.length pushed) k); Call (Routine (Print_f64 (Out ending))) ] in
      let between = text_written Stdout Vocabulary.line_between in
      puts s
        (text_written Stdout Vocabulary.line_start
        @ shown 0 Vocabulary.Same_line
        @ between @ shown 1 Vocabulary.Same_line
        @ between @ shown 2 Vocabulary.Same_line
        @ between @ shown 3 Vocabulary.Newline
        @ [ Shrink_stack (Stack_bytes.of_int (8 * List.length pushed)) ])
  | Lower.Expect { at; relation; actual; expected } ->
      let k = label s in
      let scalar = Lower.Value.scalar actual in
      (match (held_in s actual, held_in s expected) with
      | In_integer a, In_integer e -> puts s [ Cmp (a, e); Jump (holding (integer_of scalar) relation, Passed k); Push e; Push a ]
      | In_float a, In_float e ->
          f64_jump s relation a e (Passed k);
          puts s [ Movq_from_xmm (rax, e); Push rax; Movq_from_xmm (rax, a); Push rax ]);
      let shown k = [ Load_stack (rax, stack_offset 2 k); Call (Routine (printer scalar Diagnostic)) ] in
      let piece = function
        | Vocabulary.Text text -> text_written Stderr text
        | Vocabulary.Expected -> shown 0
        | Vocabulary.Got -> shown 1
      in
      puts s (List.concat_map piece (Vocabulary.expect_message at relation));
      put s (Call (Routine Expect_failed));
      mark s (Passed k)
  | Lower.Run { func; arguments } -> invoke s (Lower.Func.index func) arguments
  | Lower.If { condition; chosen; otherwise } ->
      let k = label s in
      unless s condition (Otherwise k);
      List.iter (statement s returned jumped) chosen;
      put s (Jump (Always, Joined k));
      mark s (Otherwise k);
      List.iter (statement s returned jumped) otherwise;
      mark s (Joined k)
  | Lower.While { computed; condition; body } ->
      let k = label s in
      mark s (Loop_top k);
      List.iter (definition s) computed;
      unless s condition (Loop_exit k);
      loop_body s returned k body;
      put s (Jump (Always, Loop_top k));
      mark s (Loop_exit k)
  | Lower.Range { counter; lo; hi; proved; body } ->
      let k = label s in
      let c = integer s counter in
      loaded s c (Lower.Value.index lo);
      List.iter (fun at -> alias s (Lower.Bounded.index at) c) proved;
      mark s (Loop_top k);
      compared s counter hi;
      put s (Jump (holding (integer_of (Lower.Value.scalar counter)) Vocabulary.Greater_equal, Loop_exit k));
      loop_body s returned k body;
      puts s [ Inc c; Jump (Always, Loop_top k) ];
      mark s (Loop_exit k)
  | Lower.Return r -> returned s r
  | Lower.Loop_jump jump -> jumped jump

and loop_body : type r. selection -> (selection -> r -> unit) -> int -> (r, Vocabulary.jump) Lower.statement list -> unit =
 fun s returned k body ->
  let continued = ref false in
  let jumped = function
    | Vocabulary.Break -> put s (Jump (Always, Loop_exit k))
    | Vocabulary.Continue ->
        continued := true;
        put s (Jump (Always, Loop_next k))
  in
  List.iter (statement s returned jumped) body;
  if !continued then mark s (Loop_next k)

let never_returned _ n = Vocabulary.never n

let stored_item : type k. selection -> width -> int -> virtual_register -> int -> k Lower.Value.t -> unit =
 fun s w array e j item ->
  let address =
    match Element_constant.of_bits (Int64.of_int j) with
    | Some at -> Static { array; at }
    | None ->
        let r = fresh_integer s in
        put s (Mov_imm (r, Int64.of_int j));
        Indexed { elements = e; index = By_register r }
  in
  match held_in s item with
  | In_integer from -> put s (Store_element { address; from; width = w })
  | In_float from -> put s (Store_f64_element { address; from })

let top s = function
  | Lower.Set_global { global; value } -> (
      let slot = Global (Lower.Global.index global) in
      match held_in s value with
      | In_integer r -> put s (Store_global (slot, r))
      | In_float x -> puts s [ Movq_from_xmm (rax, x); Store_global (slot, rax) ])
  | Lower.Set_array_global { global; elements = items } ->
      let k = Lower.Array_global.index global in
      let { width = w; slots } = room_of global items in
      let length = List.length items in
      let h = fresh_integer s in
      let e = fresh_integer s in
      let bytes = Vocabulary.element_bytes (Vocabulary.Some_scalar (Lower.Array_global.scalar global)) * length in
      puts s
        [ Load_global (rax, Heap_used); Add_imm (rax, imm bytes); Store_global (Heap_used, rax);
          Cmp_imm (rax, imm Vocabulary.heap_budget_bytes); Trap_if (Above, Vocabulary.Out_of_memory) ];
      puts s
        [ Lea_array (h, k); Mov_imm (rax, Int64.of_int length); Store_memory (Length_at h, rax); Mov_imm (rax, Int64.of_int slots);
          Store_memory (Capacity_at h, rax); Lea_elements (e, k); Store_memory (Elements_at h, e) ];
      List.iteri (stored_item s w k e) items
  | Lower.Main_statement found -> statement s never_returned Vocabulary.never found

let returned_value : type k. selection -> k Lower.Value.t -> unit =
 fun s value ->
  into_rax s value;
  closed s.code Returns

let returned_nothing s () = closed s.code Returns

let rec valued : type k. selection -> k Lower.valued_body -> unit =
 fun s { Lower.earlier; last } ->
  List.iter (statement s returned_value Vocabulary.never) earlier;
  match last with
  | Lower.Ends_with_return v -> returned_value s v
  | Lower.Ends_with_if { condition; chosen; otherwise } ->
      let k = label s in
      unless s condition (Otherwise k);
      valued s chosen;
      mark s (Otherwise k);
      valued s otherwise

let select f =
  let s = selection () in
  let parameters = match f with Lower.Valued { id = _; parameters; body = _ } | Lower.Void { id = _; parameters; body = _ } -> parameters in
  let count = List.length parameters in
  List.iteri
    (fun k parameter ->
      let at = count - 1 - k in
      match parameter with
      | Lower.Scalar_parameter v -> (
          match held_in s v with In_integer r -> put s (Load_argument (r, at)) | In_float x -> puts s [ Load_argument (rax, at); Movq_to_xmm (x, rax) ])
      | Lower.Array_parameter h -> put s (Load_argument (header s h, at)))
    parameters;
  (match f with
  | Lower.Valued { id = _; parameters = _; body } -> valued s body
  | Lower.Void { id = _; parameters = _; body } -> List.iter (statement s returned_nothing Vocabulary.never) body);
  selected s

let select_main main =
  let s = selection () in
  List.iter (top s) main;
  selected s
