let at position = Check.position_text (Check.position_of position)
let refused what position = Printf.sprintf "kava: refused: %s %s\n" what (at position)

let lex_refusal = function
  | Lex.Unbuilt_word (word, position) ->
      refused (Printf.sprintf "`%s` is not in kava yet" (Lex.unbuilt_text word)) position
  | Lex.Unexpected_character (c, position) ->
      refused (Printf.sprintf "the character `%s` is not in kava" (Char.escaped c)) position
  | Lex.Integer_too_large position ->
      refused ("this integer is past the largest kava reads, " ^ Lex.Magnitude.to_string Lex.Magnitude.largest) position
  | Lex.Leading_zero position -> refused "an integer starts with 0 only when it is 0" position

let parse_refusal = function
  | Parse.Unexpected token ->
      refused (Printf.sprintf "`%s` is not expected here" (Lex.text token.Lex.kind)) token.Lex.at
  | Parse.Ended_early position -> refused "the program ends before it is complete" position
  | Parse.Untyped name ->
      refused (Printf.sprintf "`%s` has no type; for now kava requires one" name.Parse.spelling) name.Parse.at
  | Parse.Untyped_return name ->
      refused (Printf.sprintf "`%s` has no return type; for now kava requires one" name.Parse.spelling) name.Parse.at

let check_refusal = function
  | Check.Unknown_name name ->
      refused (Printf.sprintf "`%s` is not bound" name.Parse.spelling) name.Parse.at
  | Check.Bound_twice name ->
      refused (Printf.sprintf "`%s` is already bound; a name is bound once" name.Parse.spelling) name.Parse.at
  | Check.Unknown_function name ->
      refused (Printf.sprintf "`%s` is not a function" name.Parse.spelling) name.Parse.at
  | Check.Not_a_value name ->
      refused (Printf.sprintf "`%s` is a function, not a value" name.Parse.spelling) name.Parse.at
  | Check.No_value name ->
      refused (Printf.sprintf "`%s` gives no value" name.Parse.spelling) name.Parse.at
  | Check.Value_dropped name ->
      refused (Printf.sprintf "`%s` gives a value this statement would drop" name.Parse.spelling) name.Parse.at
  | Check.Nothing_runs -> "kava: refused: nothing runs; the program only defines functions\n"
  | Check.Not_assignable name ->
      refused (Printf.sprintf "`%s` is not a let; only a let can be assigned" name.Parse.spelling) name.Parse.at
  | Check.Type_mismatch { at = name; wanted; found } ->
      refused
        (Printf.sprintf "`%s` has type %s where %s is wanted" name.Parse.spelling (Check.integer_text found)
           (Check.integer_text wanted))
        name.Parse.at
  | Check.Literal_too_large { at; integer } ->
      refused
        (Printf.sprintf "this literal is past the largest %s, %s" (Check.integer_text integer)
           (Check.value_text (Check.largest integer)))
        at
  | Check.Untyped_literal at -> refused "this literal has no declared type; give it one with an annotated let" at
  | Check.Zero_divisor at -> refused "this divides by a literal 0, which always traps" at
  | Check.Nested_function name ->
      refused (Printf.sprintf "`%s` is defined inside a function; kava functions are defined at the top level" name.Parse.spelling) name.Parse.at
  | Check.Missing_return name ->
      refused (Printf.sprintf "`%s` can reach its end without a return" name.Parse.spelling) name.Parse.at
  | Check.Unreachable at -> refused "this code can't be reached; it follows a return" at
  | Check.Return_outside_function at -> refused "this return is outside a function" at
  | Check.Return_without_value at -> refused "this return gives no value, but its function gives one" at
  | Check.Return_value_in_void at -> refused "this return gives a value, but its function is void" at
  | Check.Argument_count { at = name; wanted; found } ->
      let counted n = Printf.sprintf "%d argument%s" n (if n = 1 then "" else "s") in
      refused (Printf.sprintf "`%s` takes %s; this call passes %s" name.Parse.spelling (counted wanted) (counted found)) name.Parse.at

type target = Vm | Wasm | X86

let target = function
  | "vm" -> Some Vm
  | "wasm" -> Some Wasm
  | "x86" -> Some X86
  | _ -> None

let read path = In_channel.with_open_bin path In_channel.input_all

let refuse text =
  prerr_string text;
  exit 1

let checked source =
  match Lex.run source with
  | Error r -> refuse (lex_refusal r)
  | Ok tokens -> (
      match Parse.run tokens with
      | Error r -> refuse (parse_refusal r)
      | Ok program -> (
          match Check.run program with
          | Error r -> refuse (check_refusal r)
          | Ok checked -> checked))

let compile target source =
  let checked = checked source in
  match target with Vm -> Vm.run checked | Wasm -> Wasm.run checked | X86 -> X86.run checked

let permissions = function Vm | Wasm -> 0o644 | X86 -> 0o755

let usage () =
  prerr_string "usage: kava tokens FILE | kava (vm|wasm|x86) FILE OUT\n";
  exit 2

let () =
  match Array.to_list Sys.argv with
  | [ _; "tokens"; path ] -> (
      match Lex.run (read path) with
      | Error r -> refuse (lex_refusal r)
      | Ok { Lex.tokens; _ } ->
          List.iter
            (fun { Lex.kind; at = { Lex.line; column } } ->
              Printf.printf "%d:%d %s\n" line column (Lex.text kind))
            tokens)
  | [ _; name; path; out ] -> (
      match target name with
      | None -> usage ()
      | Some t ->
          let bytes = compile t (read path) in
          Out_channel.with_open_gen
            [ Open_wronly; Open_creat; Open_trunc; Open_binary ]
            (permissions t) out
            (fun channel -> Out_channel.output_string channel bytes))
  | _ -> usage ()
