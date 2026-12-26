-- A `Json.Codec` by hand is as good as one from a mark: `null` in an `Option`
-- is its `None`, a refusal keeps its path and its reason in a log, and
-- `Json.unread` says where it can't see.
import Std (Http, Json, List, Nat, Option, Rat, Result, SafeNat, Text)
import Std.Http (Client, Origin, Path)
import Std.Http.Method (Get)

-- A customer is its id, or the whole of it where the call asked for that.
type CustomerId = new Text

@[json]
type HasId = { id: Text }

instance CustomerId.json: Json.Codec CustomerId :=
  Json.Codec.viaExplained (customer => Json.JText customer.value) (match
    | Json.JText id => Ok (CustomerId id)
    | json => (Json.decode json: Result HasId Json.Error).map (found => CustomerId found.id))

-- An amount as text. `Json.mismatch` says what was found to whoever sent it,
-- and `***` to a log.
type Amount = new Rat

instance Amount.json: Json.Codec Amount := Json.Codec.viaExplained (amount => amount.value.toText) (text =>
  match Rat.ofText text with
    | Some value => Ok (Amount value)
    | None => Json.mismatch "an amount such as \"10.99\"" (Json.JText text))

-- With `Json.Codec.via` a refusal is only words, which a log doesn't show.
type Code = new Text

instance Code.json: Json.Codec Code :=
  Json.Codec.via (.value) (text => if text.length == 3 then Ok (Code text) else Err "no currency has the code ${text}")

-- A codec for the whole of an option, where `""` means none too.
def Code.maybe: Json.Codec (Option Code) :=
  Json.Codec.viaExplained (code => code.map (.value) |> .getOr "") (match
    | "" => Ok None
    | text => Ok (Some (Code text)))

def CustomerId.maybe: Json.Codec (Option CustomerId) :=
  Json.Codec.viaExplained
    (match
      | None => Json.JNull
      | Some customer => Json.encode customer)
    (match
      | Json.JNull => Ok None
      | json => (Json.decode json: Result CustomerId Json.Error).map Some)

@[json]
type Charge = {
  customer: Option CustomerId,
  payer: Option CustomerId := None,
  @[json.as CustomerId.json] owner: Option CustomerId,
  @[json.as CustomerId.maybe] agent: Option CustomerId,
  @[json.as Code.maybe] settled: Option Code,
  amount: Option Amount,
  code: Option Code
}

def Charge.none: Charge := { customer = None, owner = None, agent = None, settled = None, amount = None, code = None }

def read (text: Text): Result Charge Json.Error := Json.decodeText text

test "missing, null, an id and an object, with json.as and without" :=
  let one := Some (CustomerId "c")
  let all: Charge := { Charge.none | customer = one, payer = one, owner = one, agent = one }
  let each := (json: Text) => read "{\"customer\":${json},\"payer\":${json},\"owner\":${json},\"agent\":${json}}"
  [read "{}", each "null", each "\"c\"", each "{\"id\":\"c\",\"object\":\"customer\"}"]
    == [Ok Charge.none, Ok Charge.none, Ok all, Ok all]

test "written, and read back" :=
  let charge: Charge := { Charge.none | customer = Some (CustomerId "c"), amount = Some (Amount 10.5) }
  Json.encodeText charge == "{\"customer\":\"c\",\"payer\":null,\"agent\":null,\"settled\":\"\",\"amount\":\"10.5\"}"
    ∧ Json.decodeText (Json.encodeText charge) == Ok charge

test "the form: each may be left out" :=
  Json.outline Charge
    == "{customer?: Json, payer?: Json, owner?: Json, agent?: Json, settled?: Text, amount?: Text, code?: Text}"

def refused (text: Text): (Text, Text) := match read text with
  | Ok _ => ("", "")
  | Err error => (error.message, error.shown)

test "what is wrong, for whoever sent it and for a log" :=
  ["{\"customer\":{\"id\":7}}", "{\"customer\":{\"name\":\"Bea\"}}", "{\"amount\":\"ten\"}",
        "{\"code\":\"pounds\"}"].map refused
    == [
      ("customer.id: expected text, found 7", "customer.id: expected text, found ***"),
      ("customer: missing field \"id\"", "customer: missing field \"id\""),
      (
        "amount: expected an amount such as \"10.99\", found \"ten\"",
        "amount: expected an amount such as \"10.99\", found \"***\""
      ),
      ("code: no currency has the code pounds", "code: refused by the type's own check")
    ]

test "the line that a client's log has" :=
  let answer := Http.okText "application/json" "[{},{\"customer\":{\"id\":null}}]"
  let asked := () => Client.callFixed Get (Origin.of "http://api.example") (Path.from "charges") (List Charge)
  match Client.answeredBy (_ => answer) asked with
    | Err problem => problem.describe.endsWith "[1].customer.id: expected text, found null"
    | Ok _ => False

test "what isn't read, or can't be seen" :=
  Json.unread Charge "{\"customer\":\"c\",\"note\":1}" == Ok ["note"]
    ∧ Json.unread Charge "{\"customer\":{\"id\":\"c\",\"object\":\"customer\"}}" == Ok ["customer (read by hand)"]
