open Js_of_ocaml

type run = Refused of string | Undecodable of int | Ran of Vm.piece list * Vm.outcome

let run source =
  match Driver.checked source with
  | Error text -> Refused text
  | Ok checked -> (
      match Vm.read (Vm.run checked) with
      | Error { Vm.at_byte } -> Undecodable at_byte
      | Ok code ->
          let pieces = ref [] in
          let outcome = Vm.execute ~emit:(fun piece -> pieces := piece :: !pieces) code in
          Ran (Vm.merged (List.rev !pieces), outcome))

let text_piece text = Js.Unsafe.obj [| ("text", Js.Unsafe.inject (Js.string text)) |]

let piece = function
  | Vm.Printed text -> text_piece text
  | Vm.Drew { x1; y1; x2; y2 } as drew ->
      let numbers = Array.map (fun bits -> Js.number_of_float (Int64.float_of_bits bits)) [| x1; y1; x2; y2 |] in
      Js.Unsafe.obj
        [| ("text", Js.Unsafe.inject (Js.string (Vm.piece_text drew))); ("line", Js.Unsafe.inject (Js.array numbers)) |]

let diagnosed pieces diagnostic = List.map piece pieces @ if String.equal diagnostic "" then [] else [ text_piece diagnostic ]

let shown = function
  | Refused text -> ([ text_piece text ], Driver.refused_status)
  | Undecodable at_byte ->
      ([ text_piece (Printf.sprintf "kava: the compiled program is not VM code (byte %d)\n" at_byte) ], Driver.undecodable_status)
  | Ran (pieces, outcome) ->
      let { Driver.diagnostic; status } = Driver.shown outcome in
      (diagnosed pieces diagnostic, status)

let answer source =
  let pieces, status = shown (run source) in
  Js.Unsafe.obj
    [| ("pieces", Js.Unsafe.inject (Js.array (Array.of_list pieces))); ("status", Js.Unsafe.inject status) |]

let translated source =
  let text, status =
    match Driver.checked source with Error text -> (text, Driver.refused_status) | Ok checked -> (Pascal.run checked, 0)
  in
  Js.Unsafe.obj [| ("text", Js.Unsafe.inject (Js.string text)); ("status", Js.Unsafe.inject status) |]

let compiled source =
  match Driver.checked source with Error _ -> Js.null | Ok checked -> Js.some (Js.bytestring (Vm.run checked))

let () =
  Js.export "kavaPlayground"
    (Js.Unsafe.obj
       [| ("run", Js.Unsafe.inject (Js.wrap_callback (fun source -> answer (Js.to_string source))));
          ("pascal", Js.Unsafe.inject (Js.wrap_callback (fun source -> translated (Js.to_string source))));
          ("vm", Js.Unsafe.inject (Js.wrap_callback (fun source -> compiled (Js.to_string source)))) |])
