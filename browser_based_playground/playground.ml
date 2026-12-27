open Js_of_ocaml

type run = Refused of string | Undecodable of int | Ran of Vm.outcome

let run source =
  match Driver.checked source with
  | Error text -> Refused text
  | Ok checked -> ( match Vm.read (Vm.run checked) with Error { Vm.at_byte } -> Undecodable at_byte | Ok code -> Ran (Vm.execute code))

let shown = function
  | Refused text -> (text, Driver.refused_status)
  | Undecodable at_byte -> (Printf.sprintf "kava: the compiled program is not VM code (byte %d)\n" at_byte, Driver.undecodable_status)
  | Ran outcome ->
      let { Driver.printed; diagnostic; status } = Driver.shown outcome in
      (printed ^ diagnostic, status)

let answer source =
  let text, status = shown (run source) in
  Js.Unsafe.obj [| ("text", Js.Unsafe.inject (Js.string text)); ("status", Js.Unsafe.inject status) |]

let () =
  Js.export "kavaPlayground"
    (Js.Unsafe.obj [| ("run", Js.Unsafe.inject (Js.wrap_callback (fun source -> answer (Js.to_string source)))) |])
