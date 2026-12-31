type target = Vm | Wasm | X86

let target = function
  | "vm" -> Some Vm
  | "wasm" -> Some Wasm
  | "x86" -> Some X86
  | _ -> None

let read path = In_channel.with_open_bin path In_channel.input_all

let refuse text =
  prerr_string text;
  exit Driver.refused_status

let checked source = match Driver.checked source with Error text -> refuse text | Ok checked -> checked

let compile target source =
  let checked = checked source in
  let lowered hoisting = Lower.program ~hoisting (Check.inlined checked) in
  match target with Vm -> Vm.run checked | Wasm -> Wasm.run (lowered Wasm.hoisting) | X86 -> X86.run (lowered X86.hoisting)

let operations paths =
  let held path =
    let inlined = Check.inlined (checked (read path)) in
    Lower.constructors_held (Lower.program ~hoisting:Wasm.hoisting inlined) @ Lower.constructors_held (Lower.program ~hoisting:X86.hoisting inlined)
  in
  List.iter print_endline (List.sort_uniq compare (List.concat_map held paths))

let lowered_for_x86 path = Lower.program ~hoisting:X86.hoisting (Check.inlined (checked (read path)))
let loops path = List.iter (fun (top, after) -> Printf.printf "%x %x\n" top after) (X86.loops (lowered_for_x86 path))
let traps path = List.iter (fun at -> Printf.printf "%x\n" at) (X86.traps (lowered_for_x86 path))

let permissions = function Vm | Wasm -> 0o644 | X86 -> 0o755

let usage () =
  prerr_string "usage: kava tokens FILE | kava operations FILE... | kava loops FILE | kava traps FILE | kava (vm|wasm|x86) FILE OUT\n";
  exit Driver.usage_status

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
  | _ :: "operations" :: (_ :: _ as paths) -> operations paths
  | [ _; "loops"; path ] -> loops path
  | [ _; "traps"; path ] -> traps path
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
