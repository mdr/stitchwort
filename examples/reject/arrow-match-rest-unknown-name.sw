-- expect-error: E-UNKNOWN-NAME
-- A name misspelt after `let p <- match … with` is the error to read. The
-- `match` is `Result.map`'s receiver, and its type was an unknown made
-- where `rest` is in scope, which an arm can't solve once `rest` is a
-- pattern: every arm failed, and that failure, in a correct arm, was
-- what was reported (SW-8043).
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
      Ok ({ key, weight }, afterr)
    | _ =>
      let (key, after) <- num tokens
      Ok ({ key, weight = None }, after)
  Ok (entry, after)
