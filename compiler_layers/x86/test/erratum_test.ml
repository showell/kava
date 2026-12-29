let failures = ref 0

let fail text =
  incr failures;
  print_endline text

let shown = function None -> "None" | Some s -> "Some " ^ string_of_int s
let units_text units = String.concat "; " (List.map (fun (offset, length) -> Printf.sprintf "(%d, %d)" offset length) units)

let held name ~top units wanted =
  let got = X86.Erratum.shift ~top units in
  if got <> wanted then fail (Printf.sprintf "%s: top %d, units [%s]: %s, wanted %s" name top (units_text units) (shown got) (shown wanted))

let clean at length = at / 32 = (at + length - 1) / 32 && (at + length) mod 32 <> 0

let by_trying ~top units =
  let rec first s = if s >= 32 then None else if List.for_all (fun (offset, length) -> clean (top + s + offset) length) units then Some s else first (s + 1) in
  first 0

let () =
  held "no jumps" ~top:7 [] (Some 0);
  held "a jump inside its line" ~top:0 [ (0, 2) ] (Some 0);
  held "a jump ending on byte 30, its line's last but one" ~top:0 [ (29, 2) ] (Some 0);
  held "a jump ending on a line" ~top:0 [ (30, 2) ] (Some 2);
  held "a jump on a line's last byte ends on the line" ~top:31 [ (0, 1) ] (Some 1);
  held "a jump crossing a line" ~top:0 [ (28, 6) ] (Some 4);
  held "a forbidden window wrapping past 32" ~top:30 [ (0, 4) ] (Some 2);
  held "a 31-byte unit fits one place" ~top:7 [ (0, 31) ] (Some 25);
  held "two units leaving one gap" ~top:3 [ (0, 16); (16, 15) ] (Some 29);
  held "two units leaving none" ~top:0 [ (0, 16); (16, 16) ] None;
  held "a 32-byte unit" ~top:0 [ (0, 32) ] None;
  held "a unit past 32 bytes" ~top:5 [ (0, 40) ] None;
  held "a fused pair and a jmp, as in fib's limb loop" ~top:0x40026d [ (60, 5); (70, 2) ] (by_trying ~top:0x40026d [ (60, 5); (70, 2) ]);
  Random.init 486;
  for _ = 1 to 5000 do
    let top = Random.int 5000 in
    let units = List.init (Random.int 7) (fun _ -> (Random.int 300, 1 + Random.int 14)) in
    held "against trying every shift" ~top units (by_trying ~top units)
  done;
  if !failures > 0 then exit 1
