--| Quantities and amounts, all exact: a quantity is a whole number of
--| thousandths and an amount a whole number of cents.
namespace Billing.Money

import Std (Bool, Int, Json, List, Nat, Option, Result, Spelling, Sql, Text)

--| How much of something a line is for, to three decimals: 1.25 hours is
--| 1250 thousandths.
type Quantity = { thousandths: Nat }

--| The quantity a JSON number writes. `Err` for one with more than three
--| decimals, or below 0. An exponent past 12 either way is refused before
--| any power of ten is worked out.
def Quantity.ofJson (json: Json): Result Quantity Text := match json with
  | JNumber number =>
    if number.digits < 0 then Err "expected a quantity of 0 or more"
    else if number.exponent > 12 ∨ number.exponent < -12 then Err "expected a quantity with at most three decimals"
    else
      let digits := number.digits.toNat
      let places := number.exponent + 3
      if places ≥ 0 then Ok { thousandths = digits * Nat.pow 10 places.toNat }
      else
        let part := Nat.pow 10 (-places).toNat
        if digits % part == 0 then Ok { thousandths = digits / part }
        else Err "expected a quantity with at most three decimals"
  | _ => Err "expected a quantity, a number such as 1.25"

def Quantity.toJson (quantity: Quantity): Json :=
  if quantity.thousandths % 1000 == 0 then Json.nat (quantity.thousandths / 1000)
  else JNumber { digits = quantity.thousandths.toInt, exponent = -3 }

instance Quantity.json: Json.Codec Quantity := Json.Codec.via Quantity.toJson Quantity.ofJson

--| The VAT rates an invoice's line can have.
type Rate = | Standard | Reduced | Zero

def Rate.spelling: Spelling Rate :=
  Spelling.of (match
    | Standard => "standard"
    | Reduced => "reduced"
    | Zero => "zero")

instance Rate.json: Json.Codec Rate := Rate.spelling.json
instance Rate.stored: Sql.Stored Rate := Rate.spelling.stored

def Rate.percent: Rate → Nat
  | Standard => 20
  | Reduced => 5
  | Zero => 0

--| `amount / parts` to the nearest whole number, a half going up.
def rounded (amount parts: Nat): Nat := (2 * amount + parts) / (2 * parts)

--| A line's price before VAT, in cents. Each line is rounded by itself,
--| here and in `vatOf`, and an invoice's total is the sum of its lines'
--| rounded amounts: so what is printed adds up.
def netOf (quantity: Quantity) (price: Nat): Nat := rounded (quantity.thousandths * price) 1000

def vatOf (rate: Rate) (net: Nat): Nat := rounded (net * rate.percent) 100

--| Cents as a decimal with two places, for a spreadsheet: 1205 is `12.05`.
def decimal (cents: Nat): Text :=
  let rest := cents % 100
  "${cents / 100}.${if rest < 10 then "0" else ""}${rest}"

def quantityRead (text: Text): Result Nat Text :=
  (Json.decodeText text: Result Quantity Json.Error).map .thousandths |> .mapError .message

test "quantities to three decimals are read exactly, and others refused" :=
  ["1.25", "2", "0.001", "1.2500", "1e3"].map quantityRead == [Ok 1250, Ok 2000, Ok 1, Ok 1250, Ok 1000000]
    ∧ ["0.0001", "-1", "\"1\"", "1e400", "1e-400"].all (text => (quantityRead text).isErr)

test "a quantity is written as a number" :=
  [1250, 2000, 1].map (thousandths => Json.encodeText ({ thousandths }: Quantity)) == ["1250e-3", "2", "1e-3"]

test "a half cent goes up, line by line" :=
  netOf { thousandths = 1250 } 9999 == 12499 ∧ netOf { thousandths = 500 } 1 == 1 ∧ vatOf Standard 12499 == 2500

test "cents as a decimal" := [5, 1205, 100].map decimal == ["0.05", "12.05", "1.00"]
