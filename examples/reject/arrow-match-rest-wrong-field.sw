-- expect-error: E-TYPE-MISMATCH
-- Two fields given each other's values after `let p <- match … with`: the
-- error names the field (SW-8043).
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
      let (weight, after) <- match rest with
        | [1, ..more] =>
          let (weight, after) <- num more
          Ok (Some weight, after)
        | _ => Ok (None, rest)
      Ok ({ key = weight, weight = key }, after)
    | _ =>
      let (key, after) <- num tokens
      Ok ({ key, weight = None }, after)
  Ok (entry, after)
