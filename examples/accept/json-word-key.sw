-- A type of plain words marked `@[json]` is a map's key too: `Map Currency
-- SafeNat` is an object with the words as its keys. An instance of `Json.Key`
-- beside the type takes the mark's place.

import Std (Http, Json, Map, Option, Result, SafeNat, Text)
import Std.Http (Path, Route)
import Std.Http.Method (Post)

@[json]
type Currency = | Gbp | Eur | @[json.name "US$"] Usd

@[json]
type Rates = { rates: Map Currency SafeNat }

def Rates.read (text: Text): Result Text Text :=
  (Json.decodeText text: Result Rates Json.Error).map (rates => Json.encodeText rates) |> .mapError (.message)

test "written with the words as keys, in the map's order, and read back" :=
  Json.encodeText ({ rates = [(Usd, 3), (Gbp, 1)].toMap }: Rates) == "{\"rates\":{\"Gbp\":1,\"US$\":3}}"
    ∧ Rates.read "{\"rates\":{\"US$\":3,\"Eur\":2}}" == Ok "{\"rates\":{\"Eur\":2,\"US$\":3}}"

test "any other key is refused with the words there are, and so is one that is there twice" :=
  Rates.read "{\"rates\":{\"gbp\":1}}" == Err "rates: the key \"gbp\" isn't \"Gbp\", \"Eur\" or \"US$\""
    ∧ (Rates.read "{\"rates\":{\"Gbp\":1,\"Gbp\":2}}").isErr
    ∧ (Rates.read "{\"rates\":{\"Gbp\":1,\"\\u0047bp\":2}}").isErr

test "the outline and an OpenAPI document say which keys there are" :=
  Json.outline Rates == "{rates: {(\"Gbp\" | \"Eur\" | \"US$\"): SafeNat}}"
    ∧ (Http.OpenApi.schema (Json.shapeOf (Map Currency Text))).toText
      == "{\"type\":\"object\",\"propertyNames\":{\"type\":\"string\",\"title\":\"Currency\",\"enum\":[\"Gbp\",\"Eur\",\"US$\"]},\"additionalProperties\":{\"type\":\"string\"}}"

theorem Currency.faithful: Json.IsFaithful Currency := { whole = byComputing, fits = (scope => cases), back = cases }

--| A map by the words is read back, with nothing more to show than that they
--| are.
theorem Currency.mapFaithful: Json.IsFaithful (Map Currency SafeNat) :=
  Json.faithfulMap (Json.faithfulKeyWords Currency.faithful byComputing) Json.faithfulSafeNat

-- The type's style, and a constructor for unknown words.
@[json, json.names "snake_case"]
type Reason = | Completed | NotPlanned | @[json.other] Other (word: Text)

test "a style, and a word that isn't known" :=
  let counts: Map Reason SafeNat := [(NotPlanned, 2), (Other "spam", 1)].toMap
  let text := "{\"not_planned\":2,\"spam\":1}"
  Json.encodeText counts == text
    ∧ (Json.decodeText text: Result (Map Reason SafeNat) Json.Error).toOption == Some counts

-- Its own instance, wherever it stands, is the one that counts.
@[json]
type Size = | Small | Large

@[json]
type Stock = { left: Map Size SafeNat }

instance Size.key: Json.Key Size :=
  Json.Key.of
    (match
      | Small => "S"
      | Large => "L")
    (match
      | "S" => Ok Small
      | "L" => Ok Large
      | _ => Err "S or L")

test "a key instance of the type's own" :=
  Json.encodeText ({ left = [(Small, 1)].toMap }: Stock) == "{\"left\":{\"S\":1}}"
    ∧ Json.encodeText Small == "\"Small\""

-- Another key made from it.
type Market = new Currency

instance Market.jsonKey: Json.Key Market := Json.Key.via (.value) (value => Ok (Market value))

test "a type that wraps one is a key by it" := Json.encodeText ([(Market Eur, True)].toMap) == "{\"Eur\":true}"

def routes: Http.Routes e := [
  Route.on Post (Path.from "currency" |> .body Currency) (_ => Http.ok "done"),
  Route.on Post (Path.from "reason" |> .body Reason) (_ => Http.ok "done")
]

test "a route that takes one says its name" :=
  routes.describe == ["POST /currency body: Currency", "POST /reason body: Reason"]
