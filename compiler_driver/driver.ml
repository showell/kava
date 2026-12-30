let refused_status = 1
let undecodable_status = 2
let usage_status = 2
let broken_status = 3

let parsed source =
  match Lex.run source with
  | Error r -> Error (Lex.refusal_text r)
  | Ok tokens -> ( match Parse.run tokens with Error r -> Error (Parse.refusal_text r) | Ok program -> Ok program)

let library_refused text = "kava: kava's library is refused, which is a bug in kava:\n" ^ text

let checked source =
  match parsed Kava_library.math with
  | Error text -> Error (library_refused text)
  | Ok library -> (
      match parsed source with
      | Error text -> Error text
      | Ok program -> (
          match Check.run { Check.library; program } with
          | Ok checked -> Ok checked
          | Error (Check.Program_refused r) -> Error (Check.refusal_text r)
          | Error (Check.Library_refused r) -> Error (library_refused (Check.library_refusal_text r))))

type shown = { pieces : Vm.piece list; diagnostic : string; status : int }

let shown = function
  | Vm.Finished pieces -> { pieces; diagnostic = ""; status = 0 }
  | Vm.Trapped (pieces, trap) -> { pieces; diagnostic = Vocabulary.trap_text trap; status = Vocabulary.trap_status trap }
  | Vm.Failed (pieces, message) -> { pieces; diagnostic = message; status = Vocabulary.failure_status }
  | Vm.Broken (pieces, message) -> { pieces; diagnostic = message; status = broken_status }
