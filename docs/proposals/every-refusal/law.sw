import Std (Described, Json, List, Nat, Result, Text)

--| Stands for the gatherer: any function would do for the law.
def gathered [auto codec: Json.Codec a] (json: Json): List Json.Error := []

def decodeAll [auto codec: Json.Codec a] (json: Json): Result a (List Json.Error) :=
  match Json.decode [a := a] json with
    | Ok value => Ok value
    | Err first =>
      Err
        (match gathered [a := a] json with
          | [] => [first]
          | every => every)

theorem decodeAllEncode ∀ [a: Type] [auto codec: Json.Codec a]
    (x: a) (fits: Json.fits Described.Scope.empty (Json.shapeOf a) (Json.dataOf x))
    (back: Json.valueOf (Json.dataOf x) = Ok x):
    decodeAll (Json.encode x) = Ok x :=
  rewrite Json.decodeEncode x fits back

theorem neverEmpty ∀ [a: Type] [auto codec: Json.Codec a] (json: Json) (errors: List Json.Error)
    (refused: decodeAll [a := a] json = Err errors):
    errors ≠ [] :=
  cases
