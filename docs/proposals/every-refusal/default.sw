import Std (IO, List, Nat, Result, Text)

type Reader (a: Type) = {
  read: Nat → Result a Text,
  rules: Nat → List Text := _ => []
}

def old: Reader Nat := { read = n => if n < 10 then Ok n else Err "too big" }

def marked: Reader Nat := {
  read = n => if n < 10 then (if n % 2 == 0 then Ok n else Err "odd") else Err "too big",
  rules = n => (if n < 10 then [] else ["too big"]) ++ (if n % 2 == 0 then [] else ["odd"])
}

--| The first refusal if the type gives no others; otherwise all of them.
def all (reader: Reader a) (n: Nat): Result a (List Text) := match reader.read n with
  | Ok value => Ok value
  | Err first =>
    Err
      (match reader.rules n with
        | [] => [first]
        | every => every)

def main(): {IO} () := IO.print "${all old 11} ${all marked 11} ${all marked 4}"
