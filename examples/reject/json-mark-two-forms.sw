-- expect-error: E-MARK-FIELD
-- A number is written in one form, so a field has `json.text` or `json.digits`,
-- not both (SW-9167).
import Std (Json, List, Nat)

@[json]
type Sent = {
  @[json.text, json.digits] n: Nat,
  @[json.digits, json.text] many: List Nat,
  @[json.either, json.text, json.digits] either: Nat,
  @[json.either, json.text] fine: Nat
}

@[json, json.text, json.digits]
type Ticket = new Nat
