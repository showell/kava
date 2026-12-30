let refused path at_byte =
  Printf.eprintf "kava_vm: %s is not VM code (byte %d)\n" path at_byte;
  exit Driver.undecodable_status

let bytes_of path = In_channel.with_open_bin path In_channel.input_all
let decoded path = match Vm.read (bytes_of path) with Error { Vm.at_byte } -> refused path at_byte | Ok code -> code

let () =
  match Array.to_list Sys.argv with
  | [ _; path ] ->
      let emit piece =
        print_string (Vm.piece_text piece);
        flush stdout
      in
      let { Driver.diagnostic; status } = Driver.shown (Vm.execute ~emit (decoded path)) in
      prerr_string diagnostic;
      exit status
  | _ :: "opcodes" :: (_ :: _ as paths) ->
      let held = List.concat_map (fun path -> match Vm.opcodes_in (bytes_of path) with Error { Vm.at_byte } -> refused path at_byte | Ok seen -> seen) paths in
      List.iter (fun o -> if List.mem o held then Printf.printf "%d\n" (Char.code (Vm.opcode_byte o))) Vm.opcodes
  | _ ->
      prerr_string "usage: kava_vm FILE | kava_vm opcodes FILE...\n";
      exit Driver.usage_status
