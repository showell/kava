let () =
  match Sys.argv with
  | [| _; path |] -> (
      match Vm.read (In_channel.with_open_bin path In_channel.input_all) with
      | Error { Vm.at_byte } ->
          Printf.eprintf "kava_vm: %s is not VM code (byte %d)\n" path at_byte;
          exit 2
      | Ok code -> (
          match Vm.execute code with
          | Vm.Finished printed -> print_string printed
          | Vm.Trapped (printed, trap) ->
              print_string printed;
              flush stdout;
              prerr_string (Check.trap_text trap);
              exit (Check.trap_status trap)
          | Vm.Failed (printed, message) ->
              print_string printed;
              flush stdout;
              prerr_string message;
              exit Check.failure_status))
  | _ ->
      prerr_string "usage: kava_vm FILE\n";
      exit 2
