open Js_of_ocaml

type run = Refused of string | Undecodable of int | Ran of Vm.outcome

let refused_status = 1
let undecodable_status = 2

let run source =
  match Lex.run source with
  | Error r -> Refused (Lex.refusal_text r)
  | Ok tokens -> (
      match Parse.run tokens with
      | Error r -> Refused (Parse.refusal_text r)
      | Ok program -> (
          match Check.run program with
          | Error r -> Refused (Check.refusal_text r)
          | Ok checked -> (
              match Vm.read (Vm.run checked) with
              | Error { Vm.at_byte } -> Undecodable at_byte
              | Ok code -> Ran (Vm.execute code))))

let shown = function
  | Refused text -> (text, refused_status)
  | Undecodable at_byte -> (Printf.sprintf "kava: the compiled program is not VM code (byte %d)\n" at_byte, undecodable_status)
  | Ran (Vm.Finished printed) -> (printed, 0)
  | Ran (Vm.Trapped (printed, trap)) -> (printed ^ Check.trap_text trap, Check.trap_status trap)
  | Ran (Vm.Failed (printed, message)) -> (printed ^ message, Check.failure_status)

let answer source =
  let text, status = shown (run source) in
  Js.Unsafe.obj [| ("text", Js.Unsafe.inject (Js.string text)); ("status", Js.Unsafe.inject status) |]

let () =
  Js.export "kavaPlayground"
    (Js.Unsafe.obj [| ("run", Js.Unsafe.inject (Js.wrap_callback (fun source -> answer (Js.to_string source)))) |])
