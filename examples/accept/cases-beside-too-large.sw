-- Each of these handlers looks a person up by the digest of a token nobody
-- knows. Computed in full, the digest is too large to write out, so every case
-- of a proof about the handler is. `cases` then splits on what the handler
-- branches on in a goal computed but for the calls that can't hold that, as a
-- written `match` does (match-beside-too-large.sw). (docs/syntax.md, "cases".)
import Std (Bool, Fail, Http, List, Nat, Option, Sql, Text, Throw)
import Std.Http (Request)

@[sql]
type Owner = { id: Nat, name: Text, tokenHash: Text }

type Shop = { owners: List Owner }

def Owners.table: Sql.Table Shop Owner := Sql.table .owners (key := .id)

def doubled: (times: Nat) → (text: Text) → Text
  | Zero, text => text
  | Succ times, text => doubled times (text ++ text)

--| A digest of the kind that isn't one: two million copies of the token.
def digest (token: Text): Text := doubled 21 token

def ownerBy (token: Text): Sql.Query Shop Owner := Owners.table.all |> .whereIs .tokenHash (digest token)

def named (token: Text): {Sql Shop, Fail, Throw Text} Text := match (ownerBy token).first.fetch with
  | None => Throw.throw "nobody"
  | Some owner => owner.name

-- What the query finds is what is split.
theorem namedReads ∀ (token: Text): Sql.OnlyReads (() => named token) := rule => cases

def signedIn (request: Request): {Sql Shop, Fail, Throw Text} Text := Sql.transaction (() =>
  let owner := request.bearer.flatMap (token => (ownerBy token.reveal).first.fetch)
  (owner.orThrow "nobody").name)

-- First whether the request has a token, then what the query finds.
theorem signedInReads ∀ (request: Request): Sql.OnlyReads (() => signedIn request) := rule =>
  cases then Sql.Steps.transaction cases

-- The same with nothing said of the transaction: `cases` goes past the sealed
-- call in it (cases-opens-a-transaction.sw), in a goal as large.
theorem signedInReadsAlone ∀ (request: Request): Sql.OnlyReads (() => signedIn request) := rule => cases

type Tree = | Leaf | Node (left: Tree) (right: Tree)

def grow (n: Nat) (tree: Tree): Tree := match n with
  | 0 => tree
  | Succ m => grow m (Node tree tree)

def pick (b: Bool) (tree: Tree): Tree := match b with
  | True => tree
  | False => tree

-- No database: the tree has two million nodes written out, and `b` in none.
theorem pickGrown ∀ (b: Bool): pick b (grow 20 Leaf) = grow 20 Leaf := cases
