open Vocabulary

type exit = Returned | Jumped of Parse.jump | Branched

type refusal =
  | Unknown_name of Parse.name
  | Bound_twice of Parse.name
  | Unknown_function of Parse.name
  | Not_a_value of Parse.name
  | No_value of Parse.name
  | Value_dropped of Parse.name
  | Nothing_runs
  | Not_assignable of Parse.name
  | Never_assigned of Parse.name
  | Type_mismatch of { at : Parse.name; wanted : some_scalar; found : some_scalar }
  | Literal_too_large of { at : Parse.position; integer : integer }
  | Literal_too_small of { at : Parse.position; integer : integer }
  | Unsigned_negation of { at : Parse.position; integer : integer }
  | Untyped_literal of Parse.position
  | Zero_divisor of Parse.position
  | Argument_count of { at : Parse.name; wanted : int; found : int }
  | Nested_function of Parse.name
  | Missing_return of Parse.name
  | Unreachable of { exit : exit; at : Parse.position }
  | Return_outside_function of Parse.position
  | Jump_outside_loop of { jump : Parse.jump; at : Parse.position }
  | Return_without_value of Parse.position
  | Return_value_in_void of Parse.position
  | Array_where_scalar of { at : Parse.position; wanted : some_scalar }
  | Array_printed of { at : Parse.position; printer : Parse.name }
  | Scalar_where_array of { at : Parse.position; found : some_scalar }
  | F64_where_integer of { at : Parse.position; wanted : integer }
  | Integer_literal_where_f64 of Parse.position
  | No_conversion of { at : Parse.name; found : some_scalar }
  | F64_remainder of Parse.position
  | F64_bare_literal of Parse.position
  | Range_f64_bounds of Parse.position
  | Array_binding of Parse.name
  | Array_gives of { at : Parse.name; wanted : some_scalar; found : some_scalar }
  | Length_gives of { at : Parse.name; wanted : some_scalar }
  | Array_mismatch of { at : Parse.name; wanted : some_scalar; found : some_scalar }
  | Array_assigned of Parse.name

let scalar_text = function Some_scalar (Integer_scalar integer) -> integer_text integer | Some_scalar F64_scalar -> "f64"
let scalar_article_text = function Some_scalar (Integer_scalar _) -> "an integer" | Some_scalar F64_scalar -> "an f64"

let exit_text = function Returned -> Parse.return_text | Jumped jump -> Parse.jump_text jump | Branched -> "terminating branch"

let refusal_text = function
  | Unknown_name name -> Parse.refused_at (Printf.sprintf "`%s` is not bound" name.Parse.spelling) name.Parse.at
  | Bound_twice name -> Parse.refused_at (Printf.sprintf "`%s` is already bound; a name is bound once" name.Parse.spelling) name.Parse.at
  | Unknown_function name -> Parse.refused_at (Printf.sprintf "`%s` is not a function" name.Parse.spelling) name.Parse.at
  | Not_a_value name -> Parse.refused_at (Printf.sprintf "`%s` is a function, not a value" name.Parse.spelling) name.Parse.at
  | No_value name -> Parse.refused_at (Printf.sprintf "`%s` gives no value" name.Parse.spelling) name.Parse.at
  | Value_dropped name -> Parse.refused_at (Printf.sprintf "`%s` gives a value this statement would drop" name.Parse.spelling) name.Parse.at
  | Nothing_runs -> Parse.refused "nothing runs; the program only defines functions"
  | Not_assignable name -> Parse.refused_at (Printf.sprintf "`%s` is not a let; only a let can be assigned" name.Parse.spelling) name.Parse.at
  | Never_assigned name ->
      Parse.refused_at (Printf.sprintf "`%s` is a let that nothing assigns again; declare it const" name.Parse.spelling) name.Parse.at
  | Type_mismatch { at = name; wanted; found } ->
      Parse.refused_at
        (Printf.sprintf "`%s` has type %s where %s is wanted" name.Parse.spelling (scalar_text found) (scalar_text wanted))
        name.Parse.at
  | Literal_too_large { at; integer } ->
      Parse.refused_at
        (Printf.sprintf "this literal is past the largest %s, %s" (integer_text integer) (value_text (largest integer)))
        at
  | Literal_too_small { at; integer } ->
      Parse.refused_at
        (Printf.sprintf "this literal is past the least %s, %s" (integer_text integer) (value_text (least integer)))
        at
  | Unsigned_negation { at; integer } ->
      Parse.refused_at (Printf.sprintf "this negates a %s; kava negates only i32, i64 and f64" (integer_text integer)) at
  | Untyped_literal at -> Parse.refused_at "this literal has no declared type; give it one with an annotated const or let" at
  | Zero_divisor at -> Parse.refused_at "this divides by a literal 0, which always traps" at
  | Nested_function name ->
      Parse.refused_at (Printf.sprintf "`%s` is defined inside a function; kava functions are defined at the top level" name.Parse.spelling) name.Parse.at
  | Missing_return name -> Parse.refused_at (Printf.sprintf "`%s` can reach its end without a return" name.Parse.spelling) name.Parse.at
  | Unreachable { exit; at } -> Parse.refused_at ("unreachable code after " ^ exit_text exit) at
  | Return_outside_function at -> Parse.refused_at (Printf.sprintf "`%s` is only valid inside a function" Parse.return_text) at
  | Jump_outside_loop { jump; at } -> Parse.refused_at (Printf.sprintf "`%s` is only valid inside a loop" (Parse.jump_text jump)) at
  | Return_without_value at -> Parse.refused_at "this return gives no value, but its function gives one" at
  | Return_value_in_void at -> Parse.refused_at "this return gives a value, but its function is void" at
  | Array_where_scalar { at; wanted } -> Parse.refused_at ("an array is here where " ^ scalar_article_text wanted ^ " is wanted") at
  | Array_printed { at; printer } ->
      Parse.refused_at (Printf.sprintf "`%s` prints one integer or f64, not an array" printer.Parse.spelling) at
  | Scalar_where_array { at; found } -> Parse.refused_at (scalar_article_text found ^ " is here where an array is wanted") at
  | F64_where_integer { at; wanted } -> Parse.refused_at ("an f64 is here where " ^ integer_text wanted ^ " is wanted") at
  | Integer_literal_where_f64 at -> Parse.refused_at "an integer literal is here where an f64 is wanted; an f64 literal has a point, as in 1.0" at
  | No_conversion { at = name; found } ->
      Parse.refused_at (Printf.sprintf "`%s` takes no %s: kava has no such conversion" name.Parse.spelling (scalar_text found)) name.Parse.at
  | F64_remainder at -> Parse.refused_at "% is an integer operator; kava has no % for f64" at
  | F64_bare_literal at -> Parse.refused_at "inside an operation only 0.0, 1.0 and 2.0 stand bare; name this number with a const" at
  | Range_f64_bounds at -> Parse.refused_at "a range counts with an integer" at
  | Array_gives { at = name; wanted; found } ->
      Parse.refused_at
        (Printf.sprintf "`%s` holds %s where %s is wanted" name.Parse.spelling (scalar_text found) (scalar_text wanted))
        name.Parse.at
  | Length_gives { at = name; wanted } ->
      Parse.refused_at
        (Printf.sprintf "`%s.length` is i64 where %s is wanted" name.Parse.spelling (scalar_text wanted))
        name.Parse.at
  | Array_mismatch { at = name; wanted; found } ->
      Parse.refused_at
        (Printf.sprintf "`%s` is `%s[]` where `%s[]` is wanted" name.Parse.spelling (scalar_text found) (scalar_text wanted))
        name.Parse.at
  | Array_binding name ->
      Parse.refused_at
        (Printf.sprintf
           "`%s` is an array inside a function, a loop or an if; for now an array is a top-level const, since kava doesn't reclaim memory yet, so declare it at the top level and pass it in"
           name.Parse.spelling)
        name.Parse.at
  | Array_assigned name ->
      Parse.refused_at (Printf.sprintf "`%s` is an array; for now an array is never assigned again" name.Parse.spelling) name.Parse.at
  | Argument_count { at = name; wanted; found } ->
      let counted n = Printf.sprintf "%d argument%s" n (if n = 1 then "" else "s") in
      Parse.refused_at (Printf.sprintf "`%s` takes %s; this call passes %s" name.Parse.spelling (counted wanted) (counted found)) name.Parse.at
