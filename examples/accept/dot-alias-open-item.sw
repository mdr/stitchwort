-- A value whose type is an alias's in every part that is known: what isn't
-- known yet is the alias's own parameter, which dot notation leaves as it is.
-- `routes` is a `List (Route ?)` (what its handlers perform is open), and
-- `Http.Routes` is a list of routes whatever they perform, so `.answer` is
-- `Http.Routes.answer` without a type written on `routes`.
import Std (Http, List, Nat)
import Std.Http (Path, Route, Routes)
import Std.Http.Method (Get)

test "a pretend server in a test" :=
  let routes := [Route.fixed Get (Path.from "reports") (() => Http.ok "all well")]
  (routes.answer (Http.Test.get "/reports")).status.code == 200

def lines (n: Nat) (answer: Text): Nat :=
  let routes := [Route.fixed Get (Path.from "reports") (() => Http.ok answer)]
  routes.describe.length + n

type Tagged (a: Type) = { tag: Text, item: Option a }

type Tags (a: Type) = List (Tagged a)

def Tags.names (tags: Tags a): List Text := tags.map .tag

-- What the items hold is settled two lines below, and `.names` doesn't wait
-- for it.
def open: Nat :=
  let tags := [({ tag = "x", item = None }: Tagged _)]
  let names := tags.names
  let typed: List (Tagged Nat) := tags
  names.length + typed.length

-- `Numbered` is a list of tags of numbers only, so `.total` waits.
type Numbered = List (Tagged Nat)

def Numbered.total (tags: Numbered): Nat := tags.map (.item.getOrElse 0) |> .sum

def waits: Nat :=
  let tags := [({ tag = "x", item = None }: Tagged _)]
  let total := tags.total
  let typed: Numbered := tags
  total + typed.length

test "open" := open == 2
test "waits" := waits == 1
test "lines" := lines 1 "all well" == 2
