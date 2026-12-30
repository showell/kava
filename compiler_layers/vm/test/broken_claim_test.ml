let code =
  {
    Vm.functions = [];
    main =
      {
        Vm.arguments = 0;
        leaves = Vm.Leaves_nothing;
        slots = 0;
        ops =
          [ Vm.Constant 7L; Vm.Print { number = Vocabulary.Some_scalar Vocabulary.i64_scalar; ending = Vocabulary.Newline };
            Vm.Constant 1L; Vm.Constant 2L; Vm.Fail_unless_same_length ];
      };
    globals = 0;
    arrays = 0;
  }

let () =
  match Vm.read (Vm.encode code) with
  | Error { Vm.at_byte } ->
      Printf.printf "broken_claim_test: the VM's verifier refuses the code at byte %d\n" at_byte;
      exit 1
  | Ok verified -> (
      let pieces = ref [] in
      let { Driver.diagnostic; status } = Driver.shown (Vm.execute ~emit:(fun piece -> pieces := piece :: !pieces) verified) in
      let printed = String.concat "" (List.map Vm.piece_text (Vm.merged (List.rev !pieces))) in
      if not (String.equal printed "7\n" && status = Driver.broken_status && String.starts_with ~prefix:"kava_vm: a range loop's fixed-lengths claim is broken" diagnostic) then (
        Printf.printf "broken_claim_test: printed %S, status %d, diagnostic %S; wanted 7 printed, Driver.broken_status and the broken claim\n" printed status diagnostic;
        exit 1))
