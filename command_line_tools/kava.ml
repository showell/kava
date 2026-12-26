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
  | Error r -> refuse (Lex.refusal_text r)
  | Ok tokens -> (
      match Parse.run tokens with
      | Error r -> refuse (Parse.refusal_text r)
      | Ok program -> (
          match Check.run program with
          | Error r -> refuse (Check.refusal_text r)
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
      | Error r -> refuse (Lex.refusal_text r)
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
