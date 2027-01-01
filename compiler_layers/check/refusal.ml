open Vocabulary

type exit = Returned | Jumped of Parse.jump | Branched

type refusal =
  | Unknown_name of Parse.name
  | Bound_twice of Parse.name
  | Function_bound_twice of Parse.name
  | Unknown_function of Parse.name
  | No_value of Parse.name
  | Value_dropped of Parse.name
  | Nothing_runs
  | Not_assignable of Parse.name
  | Never_assigned of Parse.name
  | Type_mismatch of { at : Parse.position; wanted : some_scalar; found : some_scalar }
  | Literal_out_of_range of { at : Parse.position; integer : integer }
  | Unsigned_negation of { at : Parse.position; integer : integer }
  | Untyped_literal of Parse.position
  | Bare_literal_in_operation of Parse.position
  | Zero_divisor of Parse.position
  | Argument_count of { at : Parse.name; wanted : int; found : int }
  | Nested_function of Parse.name
  | Missing_return of Parse.name
  | Unreachable of { exit : exit; at : Parse.position }
  | Return_outside_function of Parse.position
  | Jump_outside_loop of { jump : Parse.jump; at : Parse.position }
  | Return_without_value of Parse.position
  | Return_value_in_void of Parse.position
  | Array_where_scalar of Parse.name
  | Not_an_array of Parse.name
  | Expression_not_an_array of Parse.position
  | F64_where_integer of Parse.position
  | Integer_literal_where_f64 of Parse.position
  | To_f64_of_f64 of Parse.name
  | No_conversion of { at : Parse.position; wanted : integer; found : some_scalar }
  | F64_remainder of Parse.position
  | F64_bare_literal of Parse.position
  | Range_f64_bounds of Parse.position
  | Array_binding of Parse.name
  | Array_mismatch of { at : Parse.position; wanted : some_scalar; found : some_scalar }

let exit_text = function Returned -> Parse.return_text | Jumped jump -> Parse.jump_text jump | Branched -> "terminating branch"

let refusal_text = function
  | Unknown_name name -> Parse.refused_at (Printf.sprintf "unknown name `%s`" name.Parse.spelling) name.Parse.at
  | Bound_twice name -> Parse.refused_at (Printf.sprintf "`%s` is already defined" name.Parse.spelling) name.Parse.at
  | Function_bound_twice name -> Parse.refused_at (Printf.sprintf "function `%s` is already defined" name.Parse.spelling) name.Parse.at
  | Unknown_function name -> Parse.refused_at (Printf.sprintf "unknown function `%s`" name.Parse.spelling) name.Parse.at
  | No_value name -> Parse.refused_at (Printf.sprintf "void function `%s` gives no value" name.Parse.spelling) name.Parse.at
  | Value_dropped name -> Parse.refused_at (Printf.sprintf "`%s` gives a value and cannot stand as a statement" name.Parse.spelling) name.Parse.at
  | Nothing_runs -> Parse.refused "nothing runs; the program only defines functions"
  | Not_assignable name -> Parse.refused_at (Printf.sprintf "cannot assign to const `%s`" name.Parse.spelling) name.Parse.at
  | Never_assigned name ->
      Parse.refused_at
        (Printf.sprintf "`%s %s` is never reassigned; declare it `%s`" Parse.let_text name.Parse.spelling Parse.const_text)
        name.Parse.at
  | Type_mismatch { at; wanted; found } -> Parse.refused_at (Printf.sprintf "expected %s, got %s" (scalar_text wanted) (scalar_text found)) at
  | Literal_out_of_range { at; integer } -> Parse.refused_at (Printf.sprintf "integer literal does not fit in %s" (integer_text integer)) at
  | Unsigned_negation { at; integer } -> Parse.refused_at (Printf.sprintf "cannot negate unsigned %s" (integer_text integer)) at
  | Untyped_literal at -> Parse.refused_at "literal has no declared type; give it one with a typed const or let" at
  | Bare_literal_in_operation at ->
      Parse.refused_at "inside an integer operation only 0, 1, 2 may stand bare; name this number with a const" at
  | Zero_divisor at -> Parse.refused_at "division or remainder by literal 0 always traps" at
  | Nested_function name ->
      Parse.refused_at (Printf.sprintf "`%s` is defined inside a function; kava functions are defined at the top level" name.Parse.spelling) name.Parse.at
  | Missing_return name -> Parse.refused_at (Printf.sprintf "function `%s` may end without returning" name.Parse.spelling) name.Parse.at
  | Unreachable { exit; at } -> Parse.refused_at ("unreachable code after " ^ exit_text exit) at
  | Return_outside_function at -> Parse.refused_at (Printf.sprintf "`%s` is only valid inside a function" Parse.return_text) at
  | Jump_outside_loop { jump; at } -> Parse.refused_at (Printf.sprintf "`%s` is only valid inside a loop" (Parse.jump_text jump)) at
  | Return_without_value at -> Parse.refused_at "non-void function must return a value" at
  | Return_value_in_void at -> Parse.refused_at "void function cannot return a value" at
  | Array_where_scalar name -> Parse.refused_at (Printf.sprintf "array `%s` cannot be used as a scalar value" name.Parse.spelling) name.Parse.at
  | Not_an_array name -> Parse.refused_at (Printf.sprintf "`%s` is not an array" name.Parse.spelling) name.Parse.at
  | Expression_not_an_array at -> Parse.refused_at "`<expr>` is not an array" at
  | F64_where_integer at -> Parse.refused_at (Printf.sprintf "%s where an integer is expected" (scalar_text (Some_scalar F64_scalar))) at
  | Integer_literal_where_f64 at -> Parse.refused_at (Printf.sprintf "integer literal where %s is expected" (scalar_text (Some_scalar F64_scalar))) at
  | To_f64_of_f64 name -> Parse.refused_at (Printf.sprintf "%s expects an integer, not %s" name.Parse.spelling (scalar_text (Some_scalar F64_scalar))) name.Parse.at
  | No_conversion { at; wanted; found } -> Parse.refused_at (Printf.sprintf "no conversion from %s to %s" (scalar_text found) (integer_text wanted)) at
  | F64_remainder at -> Parse.refused_at (Printf.sprintf "`%s` is not defined for %s" Parse.remainder_text (scalar_text (Some_scalar F64_scalar))) at
  | F64_bare_literal at -> Parse.refused_at "inside an operation only 0.0, 1.0 and 2.0 stand bare; name this number with a const" at
  | Range_f64_bounds at -> Parse.refused_at (Printf.sprintf "range bounds must be integers, not %s" (scalar_text (Some_scalar F64_scalar))) at
  | Array_mismatch { at; wanted; found } -> Parse.refused_at (Printf.sprintf "expected %s[], got %s[]" (scalar_text wanted) (scalar_text found)) at
  | Array_binding name ->
      Parse.refused_at
        (Printf.sprintf
           "`%s` is an array inside a function, a loop or an if; for now an array is a top-level const, since kava doesn't reclaim memory yet, so declare it at the top level and pass it in"
           name.Parse.spelling)
        name.Parse.at
  | Argument_count { at = name; wanted; found } ->
      Parse.refused_at (Printf.sprintf "`%s` expects %d arguments, got %d" name.Parse.spelling wanted found) name.Parse.at
