import Std (Http, IO, Json, List, Nat, Option, Result, SafeNat, Text, Throw)
import Std.Http (ApiError, Status)
import Std.Json (JObject, JList, JText)

@[json]
type Ask = { postcode: Text, grams: SafeNat }

@[json]
type Quote = { @[json.digits] pence: Nat }

type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

def Weight.parse (grams: Nat): Option Weight := if h: 0 < grams ∧ grams ≤ 30000 then Some { grams, ok = h } else None

def zoneRate (postcode: Text): Option Nat := match postcode with
  | "EH" ++ _ => Some 4
  | "IV" ++ _ => Some 7
  | _ => None

--| Both, or every refusal of either: the second is run even when the first refuses.
def both (first: () → {Throw (List err)} a) (second: () → {Throw (List err)} b): {Throw (List err)} (a, b) :=
  match (Throw.toResult first, Throw.toResult second) with
    | (Ok x, Ok y) => (x, y)
    | (Err xs, Ok _) => Throw.throw xs
    | (Ok _, Err ys) => Throw.throw ys
    | (Err xs, Err ys) => Throw.throw (xs ++ ys)

--| One check of a handler's own: its refusal is a list of one.
def one (prog: () → {Throw err} a): {Throw (List err)} a := Throw.mapError (error => [error]) prog

--| Several refusals as one answer: the first's status, and all of them in `details.problems`.
def together (prog: () → {Throw (List ApiError)} a): {Throw ApiError} a :=
  Throw.mapError
    (errors =>
      match errors with
        | [only] => only
        | _ => {
          status = ((errors.head).map (.status)).getOrElse Status.unprocessable,
          code = "refused",
          message = "${errors.length} things are wrong",
          details = JObject [
            (
              "problems",
              JList (errors.map (error => JObject [("code", JText error.code), ("message", JText error.message)]))
            )
          ]
        })
    prog

def weightOf (ask: Ask): {Throw ApiError} Weight :=
  let Some weight := Weight.parse ask.grams.toNat
    else Http.refuse Status.unprocessable "weight_refused" "a parcel weighs between 1 g and 30 kg"
  weight

def rateOf (ask: Ask): {Throw ApiError} Nat :=
  let Some rate := zoneRate ask.postcode else Http.refuse Status.unprocessable "no_delivery" "we don't deliver there"
  rate

def quote (ask: Ask): {Throw ApiError} Quote :=
  let (weight, rate) := together (() => both (() => one (() => weightOf ask)) (() => one (() => rateOf ask)))
  { pence = 250 + rate * (weight.grams / 100) }

def said (postcode: Text) (grams: SafeNat): Text :=
  ((Http.answer (_ => Http.ok (quote { postcode, grams })) (Http.Test.get "/")).body.toText).getOrElse "?"

def main(): {IO} () :=
  IO.print (said "EH1" 1200)
  IO.print (said "XX1" 1200)
  IO.print (said "XX1" 0)
