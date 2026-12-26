-- A UK Open Banking balances answer (assembled from the fields of the v3.1.11
-- Balances page) through today's `@[json]` (SW-8610):
-- PascalCase keys, an amount as decimal text, an envelope. Run:
-- stitchwort run docs/proposals/json-mapping/openbanking.sw
namespace Probe

import Std (Instant, IO, Json, List, Option, Result, SafeNat, Spelling, Text)
import Std.Json (JNumber)

-- WANTED: a decimal type in std with this codec, `@[json.as Json.decimalText]`.
type Decimal = { number: Json.Number }

instance Decimal.json: Json.Codec Decimal := Json.Codec.via (decimal => decimal.number.toText) (text =>
  match Json.parse text with
    | Ok (JNumber number) => Ok { number }
    | _ => Err "expected a decimal number in quotes such as \"1230.00\"")

type Side = | Credit | Debit

instance Side.json: Json.Codec Side :=
  (Spelling.of (match
    | Credit => "Credit"
    | Debit => "Debit")).json

-- WANTED: `@[json.names "PascalCase"]` on each type in place of every name.
@[json]
type Money = {
  @[json.name "Amount"] amount: Decimal,
  @[json.name "Currency"] currency: Text
}

@[json]
type Balance = {
  @[json.name "AccountId"] accountId: Text,
  @[json.name "Amount"] amount: Money,
  @[json.name "CreditDebitIndicator"] side: Side,
  @[json.name "Type"] kind: Text,
  @[json.name "DateTime"] at: Instant
}

@[json]
type Balances = { @[json.name "Balance"] balance: List Balance }

@[json]
type Meta = { @[json.name "TotalPages"] totalPages: Option SafeNat }

@[json]
type Answer = {
  @[json.name "Data"] data: Balances,
  @[json.name "Meta"] meta: Meta
}

def show (text: Text): {IO} () := match (Json.decodeText text: Result Answer Json.Error) with
  | Ok answer => IO.print "ok: ${Json.encodeText answer}"
  | Err error => IO.print error.message

def answer (amount: Text): Text :=
  "{\"Data\":{\"Balance\":[{\"AccountId\":\"22289\",\"Amount\":{\"Amount\":${amount},\"Currency\":\"GBP\"},\"CreditDebitIndicator\":\"Credit\",\"Type\":\"InterimAvailable\",\"DateTime\":\"2017-04-05T10:43:07+00:00\",\"CreditLine\":[{\"Included\":true,\"Amount\":{\"Amount\":\"1000.00\",\"Currency\":\"GBP\"},\"Type\":\"Pre-Agreed\"}]}]},\"Links\":{\"Self\":\"https://api.alphabank.com/open-banking/v3.1/aisp/accounts/22289/balances/\"},\"Meta\":{\"TotalPages\":1}}"

def main(): {IO} () :=
  show (answer "\"1230.00\"")
  show (answer "1230.00")
  show (answer "\"12,30\"")
