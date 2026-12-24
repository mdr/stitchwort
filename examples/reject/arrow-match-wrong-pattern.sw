-- expect-error: E-TYPE-MISMATCH
-- `let (weight, after, x) <- match … with` over arms that give pairs: the
-- error is at the pattern, which asks for a triple, not in an arm
-- (SW-8043).
import Std (List, Option, Result)

type Fault = { at: Nat, problem: Text }

type Entry = { key: Nat, weight: Option Nat }

def num (tokens: List Nat): Result (Nat, List Nat) Fault :=
  match tokens with
    | [n, ..rest] => Ok (n, rest)
    | [] => Err { at = 0, problem = "a number" }

def entry (tokens: List Nat): Result (Entry, List Nat) Fault :=
  let (entry, after) <- match tokens with
    | [0, key, ..rest] =>
      let (weight, after, x) <- match rest with
        | [1, ..more] =>
          let (weight, after) <- num more
          Ok (Some weight, after)
        | _ => Ok (None, rest)
      Ok ({ key, weight }, after)
    | _ =>
      let (key, after) <- num tokens
      Ok ({ key, weight = None }, after)
  Ok (entry, after)
