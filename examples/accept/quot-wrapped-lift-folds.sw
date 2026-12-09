-- A record around a `Quot.lift`, `{ raw = Quot.lift f h q.raw }`, is a
-- wrapped lift leaf (docs/core.md, "The lift rule"; D4026): on a quotient
-- that isn't a `Quot.mk`, `q.bump 1` stays folded, so a goal shows
-- `(q.bump 1).bump 2` rather than two lifts and their respect proofs. The
-- fold changes only what is shown: the call is still equal to its body
-- (`unfolds`, `nested`), its field is the stuck lift (`field`), a `match`
-- takes it apart (`matched`), and on a `Quot.mk` it computes (`computes`).
-- A running program or test builds the record (`main`, the test).
--
--   $ stitchwort run examples/accept/quot-wrapped-lift-folds.sw
--   3

import Std (Eq, IO, Nat, Quot)

type Raw = { a: Nat, b: Nat }

def Raw.Same (x y: Raw): Prop := x.a + x.b = y.a + y.b

def Raw.bump (x: Raw) (n: Nat): Raw := { x | a = x.a + n }

theorem Raw.bumpRespects ∀ (n: Nat) (x y: Raw) (same: Raw.Same x y): Raw.Same (x.bump n) (y.bump n) := arithmetic

type Q = { raw: Quot Raw Raw.Same }

def Q.bumpFn (n: Nat) (x: Raw): Quot Raw Raw.Same := Quot.mk (x.bump n)

theorem Q.bumpFnRespects ∀ (n: Nat) (x y: Raw) (same: Raw.Same x y): Q.bumpFn n x = Q.bumpFn n y :=
  Quot.sound (Raw.bumpRespects n x y same)

def Q.bump (q: Q) (n: Nat): Q := { raw = Quot.lift (Q.bumpFn n) (Q.bumpFnRespects n) q.raw }

def Q.total (q: Q): Nat := Quot.lift (x => x.a + x.b) (x y same => same) q.raw

theorem unfolds ∀ (q: Q): q.bump 1 = { raw = Quot.lift (Q.bumpFn 1) (Q.bumpFnRespects 1) q.raw } := byComputing

theorem nested ∀ (q: Q): (q.bump 1).bump 2 = { raw = Quot.lift (Q.bumpFn 2) (Q.bumpFnRespects 2) (q.bump 1).raw } :=
  byComputing

theorem field ∀ (q: Q): (q.bump 1).raw = Quot.lift (Q.bumpFn 1) (Q.bumpFnRespects 1) q.raw := byComputing

def rawOf (q: Q): Quot Raw Raw.Same := match q with | { raw = r } => r

theorem matched ∀ (q: Q): rawOf (q.bump 1) = (q.bump 1).raw := byComputing

theorem computes ∀ (r: Raw): ({ raw = Quot.mk r }: Q).bump 1 = { raw = Quot.mk (r.bump 1) } := byComputing

theorem itself ∀ (q: Q): (q.bump 1).bump 2 = (q.bump 1).bump 2 := byComputing

def main(): {IO} () := IO.print (({ raw = Quot.mk { a = 1, b = 1 } }: Q).bump 1).total.toText

test "a running test builds the record" := ((({ raw = Quot.mk { a = 1, b = 1 } }: Q).bump 1).bump 2).total == 5
