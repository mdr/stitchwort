-- A merge where one side is the base gives the other side.
namespace Patch.Spec
import Patch (..)
import Std (DecEq, List, Option)

theorem plainSame ∀ [auto eq: DecEq a] (items: List a): plainDiff items items = items.map Keep := match items with
  | [] => byComputing
  | [x, ..xs] => rewrite plainSame xs, DecEq.refl x

theorem settleMine ∀ [auto eq: DecEq a] (chunk: Chunk a)
    (same: chunk.mine = chunk.base):
    chunk.settle = Settled chunk.theirs :=
  rewrite same, DecEq.refl chunk.base

theorem settleTheirs ∀ [auto eq: DecEq a] (chunk: Chunk a)
    (same: chunk.theirs = chunk.base):
    chunk.settle = Settled chunk.mine :=
  rewrite same, DecEq.refl chunk.base then
    match unchanged: chunk.mine == chunk.base with
      | True => rewrite unchanged.read
      | False => byComputing

theorem consResult ∀ [some: Option (List a)] [front result: List a] (y: a)
    (made: some.map (after => front ++ after) = Some result):
    some.map (after => [y, ..front ++ after]) = Some [y, ..result] :=
  cases

--| A script's side is all kept, so an insertion on the other side is taken first.
theorem walkInsertTheirs ∀ [auto eq: DecEq a] (base: List a) (y: a) (more: List (Edit a)):
    walkBoth (base.map Keep) [Insert y, ..more]
      = (let after := walkBoth (base.map Keep) more;
         { after | open = { after.open | theirs = [y, ..after.open.theirs] } }) :=
  match base with
    | [] => byComputing
    | [b, ..bs] => byComputing

type MineKept (a: Type) (walk: Walk a) (result: List a): Prop = {
  same: walk.open.mine = walk.open.base,
  rest: (settled walk.pieces).map (after => walk.open.theirs ++ after) = Some result
}

type TheirsKept (a: Type) (walk: Walk a) (result: List a): Prop = {
  same: walk.open.theirs = walk.open.base,
  rest: (settled walk.pieces).map (after => walk.open.mine ++ after) = Some result
}

theorem mineClosed ∀ [auto eq: DecEq a] (walk: Walk a) (result: List a)
    (kept: MineKept a walk result):
    settled walk.closed = Some result :=
  rewrite settleMine walk.open kept.same then kept.rest

theorem theirsClosed ∀ [auto eq: DecEq a] (walk: Walk a) (result: List a)
    (kept: TheirsKept a walk result):
    settled walk.closed = Some result :=
  rewrite settleTheirs walk.open kept.same then kept.rest

theorem walkMineKept ∀ [auto eq: DecEq a] (theirs: List (Edit a)):
    MineKept a (walkBoth ((oldSide theirs).map Keep) theirs) (newSide theirs) :=
  match theirs with
    | [] => { same = byComputing, rest = byComputing }
    | [Insert y, ..more] =>
      let ih := walkMineKept more
      rewrite walkInsertTheirs (oldSide more) y more then { same = ih.same, rest = consResult y ih.rest }
    | [Keep x, ..more] =>
      let ih := mineClosed _ _ (walkMineKept more)
      { same = byComputing, rest = (rewrite ih) }
    | [Delete x, ..more] =>
      let ih := walkMineKept more
      { same = (rewrite ih.same), rest = ih.rest }

theorem walkTheirsKept ∀ [auto eq: DecEq a] (mine: List (Edit a)):
    TheirsKept a (walkBoth mine ((oldSide mine).map Keep)) (newSide mine) :=
  match mine with
    | [] => { same = byComputing, rest = byComputing }
    | [Insert y, ..more] =>
      let ih := walkTheirsKept more
      { same = ih.same, rest = consResult y ih.rest }
    | [Keep x, ..more] =>
      let ih := theirsClosed _ _ (walkTheirsKept more)
      { same = byComputing, rest = (rewrite ih) }
    | [Delete x, ..more] =>
      let ih := walkTheirsKept more
      { same = (rewrite ih.same), rest = ih.rest }
