-- Chapter 16: a number with decimals in somebody else's JSON.
import Std (Date, Json, List, Option, Rat, Text)

-- begin decimal
--| Degrees Celsius with the digits that the service sent, such as 24.1.
type Degrees = { sent: Json.Number }

instance Degrees.json: Json.Codec Degrees :=
  Json.Codec.via (degrees => Json.JNumber degrees.sent) (match
    | Json.JNumber sent => Ok { sent }
    | _ => Err "expected a number of degrees")

@[json]
type Forecast = { day: Date, high: Option Degrees }

--| For a person to read.
def Degrees.shown (degrees: Degrees): Text := "${degrees.sent.plain}°C"

--| For arithmetic, exact. `None` for a number such as `1e400`, which nobody's weather is.
def Degrees.exact (degrees: Degrees): Option Rat := Rat.ofText degrees.sent.plain

--| Freezing or colder.
def Degrees.freezes (degrees: Degrees): Bool := degrees.exact.any (exact => exact ≤ 0)
-- end decimal

-- begin decimal-tests
def read (text: Text): Option Forecast := (Json.decodeText text).toOption

test "a temperature is read, shown and written back with the digits it came with" :=
  let sent := "{\"day\":\"2027-01-04\",\"high\":-0.5}"
  let forecast := read sent
  forecast.flatMap .high |> .map .shown == Some "-0.5°C"
    ∧ forecast.flatMap .high |> .map .freezes == Some True
    ∧ forecast.map Json.encodeText == Some sent

test "one without decimals, and none at all" :=
  read "{\"day\":\"2027-01-04\",\"high\":7}" |> .flatMap .high |> .map .shown == Some "7°C"
    ∧ read "{\"day\":\"2027-01-04\",\"high\":null}" |> .map (.high.isNone) == Some True
-- end decimal-tests
