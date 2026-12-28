let lacking_status = 3

let read path = In_channel.with_open_bin path In_channel.input_all

let () =
  match Sys.argv with
  | [| _; source; out |] -> (
      match Driver.checked (read source) with
      | Error text ->
          prerr_string text;
          exit Driver.refused_status
      | Ok checked -> (
          match Pascal.run checked with
          | Error lacking ->
              prerr_string (Pascal.lacking_text lacking);
              exit lacking_status
          | Ok program -> Out_channel.with_open_bin out (fun channel -> Out_channel.output_string channel program)))
  | _ ->
      prerr_string "usage: kava_pascal SOURCE OUT.pas\n";
      exit Driver.usage_status
