-- `++` on texts and lists only: every hash here must be the same on the
-- baseline binary and on SW-7716's.
namespace Probe.Join

import Std (List, Nat, Text)

def greet (name: Text): Text := "hello, " ++ name ++ "!"

def both (xs ys: List Nat): List Nat := xs ++ [0] ++ ys

def suffixed (names: List Text): List Text := names.map (++ "!")

def prefixed (names: List Text): List Text := names.map ("> " ++)

def flat (xss: List (List Nat)): List Nat := xss.foldLeft [] (acc xs => acc ++ xs)

def later (names: List Text): List Text :=
  let join := a b => a ++ b
  names.map (join "x")

def kind (t: Text): Nat := match t with
  | "def" => 1
  | "-" ++ rest => rest.length
  | _ => 0

def firstOr (xs: List Nat) (d: Nat): Nat := match xs ++ [d] with
  | [x, .._] => x
  | [] => d

theorem bothLength ∀ (xs ys: List Nat): (both xs ys).length = xs.length + (1 + ys.length) :=
  rewrite List.lengthAppend xs ([0] ++ ys), List.lengthAppend [0] ys

theorem greetAda: greet "Ada" = "hello, Ada!" := byComputing

test "kind" := kind "-abc" == 3 ∧ kind "def" == 1
