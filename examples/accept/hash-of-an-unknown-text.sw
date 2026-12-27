-- The hash of a text that nobody knows is a call that waits, in a proof as in
-- a goal, where a known one's is computed. So a rule may say whose token a
-- request carries. (docs/syntax.md, "Crypto".)
import Std (Bool, Crypto, Fail, Http, List, Nat, Option, Secret, Sql, Text, Throw)
import Std.Http (Request)

@[sql]
type Owner = { id: Nat, name: Text, tokenHash: Text }

type Shop = { owners: List Owner }

def Owners.table: Sql.Table Shop Owner := Sql.table .owners (key := .id)

def ownerBy (token: Secret): Sql.Query Shop Owner :=
  Owners.table.all |> .whereIs .tokenHash (Crypto.sha256Hex token.reveal)

def signedIn (request: Request) (handler: Owner → {Sql Shop, Fail, Throw Text} Text):
    {Sql Shop, Fail, Throw Text} Text :=
  Sql.transaction (() =>
    let owner := request.bearer.flatMap (token => (ownerBy token).first.fetch)
    handler (owner.orThrow "nobody"))

--| Whoever's token the request carries.
def Sent (request: Request) (owner: Owner): Prop :=
  ∃ (token: Secret) => request.bearer = Some token ∧ owner.tokenHash = Crypto.sha256Hex token.reveal

-- Its decision procedure is made with the hash written out.
type Apart (request: Request) (shop: Shop): Prop = {
  others: ∀ (owner ∈ shop.owners) => Sent request owner → owner.id ≠ 7
}

-- As a signature is checked: a hash of a hash, of two texts nobody knows.
type Signed (key body: Text) (owners: List Owner): Prop = {
  others: ∀ (owner ∈ owners) => owner.tokenHash = Crypto.hex (Crypto.hmacSha256 key.utf8 body.utf8) → owner.id ≠ 7
}

theorem nameKeeps ∀ (shop: Shop) (way: Sql.Way) (request: Request)
    (before: Apart request shop):
    Sql.keeps (shop => Apart request shop) shop way (Sql.outcome (() => signedIn request .name)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match bearer: request.bearer with
      | None => before
      | Some token =>
        match found: (ownerBy token).first.means way shop with
          | None => before
          | Some owner => before

theorem nameSteps ∀ (request asked: Request): Sql.Steps (shop => Apart asked shop) (() => signedIn request .name) :=
  cases then Sql.Steps.transaction cases

theorem sentCarries ∀ (request: Request) (shop: Shop) (owner: Owner)
    (there: owner ∈ shop.owners)
    (sent: Sent request owner)
    (apart: Apart request shop):
    owner.id ≠ 7 ∧ request.bearer ≠ None :=
  match sent with | Witness token (carried, _) => (apart.others owner there sent, rewrite carried then cases)
