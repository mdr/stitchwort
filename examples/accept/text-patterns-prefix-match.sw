-- A `match` as the whole of an arm that names a text's rest.
import Std (Nat, Option, Text)

def sized (text: Text) (n: Nat): Nat := match text with
  | "a" ++ _rest =>
    match n with
      | 0 => 1
      | _ => 2
  | "b" ++ rest =>
    match n with
      | 0 => rest.length
      | Succ k => sized rest k
  | _ => 0

def inside (option: Option Nat) (text: Text): Nat := match option, text with
  | Some n, "-" ++ rest =>
    match n, rest with
      | 0, "x" ++ more => more.length
      | _, _ => n
  | _, _ => 7

theorem same ∀ (text: Text) (n: Nat): n + 0 = n := match text with
  | "a" ++ _rest =>
    match n with
      | 0 => byComputing
      | Succ _ => byComputing
  | _ => byComputing

test "the match's first arm" := sized "abc" 0 == 1
test "its second" := sized "abc" 5 == 2
test "through the rest" := sized "bba" 9 == 2
test "the rest is used" := sized "bcd" 0 == 2
test "neither start" := sized "c" 0 == 0
test "a second start" := inside (Some 0) "-xyz" == 2
test "the match falls through" := inside (Some 4) "-xyz" == 4
test "the arm falls through" := inside (Some 4) "xyz" == 7
