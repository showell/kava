let () =
  match Sys.argv with
  | [| _; path |] -> (
      match Vm.read (In_channel.with_open_bin path In_channel.input_all) with
      | Error { Vm.at_byte } ->
          Printf.eprintf "kava_vm: %s is not VM code (byte %d)\n" path at_byte;
          exit Driver.undecodable_status
      | Ok code ->
          let { Driver.printed; diagnostic; status } = Driver.shown (Vm.execute code) in
          print_string printed;
          flush stdout;
          prerr_string diagnostic;
          exit status)
  | _ ->
      prerr_string "usage: kava_vm FILE\n";
      exit Driver.usage_status
