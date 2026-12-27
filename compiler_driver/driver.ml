let refused_status = 1
let undecodable_status = 2
let usage_status = 2

let checked source =
  match Lex.run source with
  | Error r -> Error (Lex.refusal_text r)
  | Ok tokens -> (
      match Parse.run tokens with
      | Error r -> Error (Parse.refusal_text r)
      | Ok program -> ( match Check.run program with Error r -> Error (Check.refusal_text r) | Ok checked -> Ok checked))

type shown = { printed : string; diagnostic : string; status : int }

let shown = function
  | Vm.Finished printed -> { printed; diagnostic = ""; status = 0 }
  | Vm.Trapped (printed, trap) -> { printed; diagnostic = Check.trap_text trap; status = Check.trap_status trap }
  | Vm.Failed (printed, message) -> { printed; diagnostic = message; status = Check.failure_status }
