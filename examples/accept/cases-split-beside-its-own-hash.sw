-- `cases` on a value inside the very thing that is too large to write out: the
-- token is what is hashed, and what is split. In no reading of what the digest
-- computes to can the token be left out, so the split is made in the goal as it
-- is written, as a hand-written `match` is (match-beside-too-large.sw). Where
-- the token isn't split, the digest stays a call (cases-beside-too-large.sw).
import Std (Bool, Nat, Option, Text)

def doubled: (times: Nat) → (text: Text) → Text
  | Zero, text => text
  | Succ times, text => doubled times (text ++ text)

--| A digest of the kind that isn't one: two million copies of the token.
def digest (token: Text): Text := doubled 21 token

def ofToken (token: Text): Text := if token == "" then digest token else digest token

theorem alwaysDigested ∀ (token: Text): ofToken token = digest token := cases

def ofOption (token: Option Text): Text := match token with
  | None => digest ""
  | Some given => digest given

theorem optionDigested ∀ (token: Option Text): ofOption token = digest (token.getOr "") := cases

-- A tree whose every leaf is about `b`: over two million nodes written out.
type Tree = | Leaf | Node (left: Tree) (right: Tree)

def grow (n: Nat) (tree: Tree): Tree := match n with
  | 0 => tree
  | Succ m => grow m (Node tree tree)

def seed (b: Bool): Tree := match b with
  | True => Leaf
  | False => Node Leaf Leaf

def pick (b: Bool) (tree: Tree): Tree := match b with
  | True => tree
  | False => tree

theorem pickGrown ∀ (b: Bool): pick b (grow 20 (seed b)) = grow 20 (seed b) := cases
