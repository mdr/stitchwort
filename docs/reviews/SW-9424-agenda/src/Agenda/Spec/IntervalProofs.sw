-- The lemmas behind the statements about intervals in `Spec.sw`.
namespace Agenda.Spec
import Agenda (..)
import Std (Bool, List, Nat, Ord)

def startsFirst (a b: Interval): Bool := a.start <= b.start

theorem overlapMinute ∀ (a b: Interval): a.overlaps b ↔ (∃ (m: Nat) => a.holds m ∧ b.holds m) := {
  forward = h =>
    let inside: Nat.max a.start b.start < Nat.min a.stop b.stop := h
    (Nat.max a.start b.start, Both arithmetic arithmetic, Both arithmetic arithmetic),
  backward = h =>
    let (m, inA, inB) := h
    let (a1, a2) := inA.read
    let (b1, b2) := inB.read
    (arithmetic: Nat.max a.start b.start < Nat.min a.stop b.stop)
}

theorem leHeadTrans ∀ (a b: Interval) (rest: List Interval)
    (ab: a.start ≤ b.start)
    (bRest: List.LeHead startsFirst b rest):
    List.LeHead startsFirst a rest :=
  match rest with
    | [] => ()
    | [c, .._] =>
      let bc: b.start ≤ c.start := bRest
      (arithmetic: a.start ≤ c.start)

--| Two intervals that overlap or touch, joined.
theorem joinedHolds ∀ (a b: Interval) (m: Nat)
    (order: a.start ≤ b.start)
    (touches: b.start ≤ a.stop):
    ({ start = a.start, stop = Nat.max a.stop b.stop }: Interval).holds m = (a.holds m || b.holds m) :=
  cases

theorem mergeFromCovers ∀ (current: Interval) (rest: List Interval) (m: Nat)
    (sorted: List.Sorted startsFirst [current, ..rest]):
    covered (current.mergeFrom rest) m = (current.holds m || covered rest m) :=
  match induct (current.mergeFrom rest) with
    | eq1 _ => cases
    | eq2IfTrue one next more touches ih =>
      let (order, nextFirst, moreSorted) := sorted
      rewrite ih (Both (leHeadTrans { one | stop = Nat.max one.stop next.stop } next more order nextFirst) moreSorted),
          joinedHolds one next m order touches,
          Bool.orAssoc
    | eq2IfFalse one next more apart ih => rewrite ih sorted.right

theorem sortedByStart ∀ (xs: List Interval): List.Sorted startsFirst (xs.sortOn (.start)) :=
  rewrite List.sortOnEq xs (.start) then
    List.sortedCong
      (x y => (Ord.compare x.start y.start).isLessEq)
      startsFirst
      (x y => Nat.compareLeq x.start y.start) _
      (List.sortBySorted (x y => Ord.compare x.start y.start) (x y => Nat.compareTotal x.start y.start) xs)

theorem withoutEmptyCovers ∀ (busy: List Interval) (m: Nat):
    covered (busy.filter (interval => !interval.isEmpty)) m = covered busy m :=
  match busy with
    | [] => byComputing
    | [one, ..rest] =>
      let ih := withoutEmptyCovers rest m
      match empty: one.isEmpty with
        | True =>
          let none: one.holds m = False := cases
          rewrite none, ih
        | False => rewrite ih

theorem mergeCovers ∀ (busy: List Interval) (m: Nat): covered (Interval.merge busy) m = covered busy m :=
  let some := busy.filter (interval => !interval.isEmpty)
  let sameMinutes: covered (some.sortOn (.start)) m = covered busy m :=
    rewrite List.anyPerm _ _ (List.sortOnPerm some (.start)) (.holds m), withoutEmptyCovers busy m
  let sorted := sortedByStart some
  match order: some.sortOn (.start) with
    | [] => sameMinutes
    | [first, ..rest] => rewrite mergeFromCovers first rest m sorted then sameMinutes

theorem mergeFromAfter ∀ (before: Nat) (current: Interval) (rest: List Interval)
    (h: before < current.start):
    StartAfter before (current.mergeFrom rest) :=
  match induct (current.mergeFrom rest) with
    | eq1 _ => h
    | eq2IfTrue _ _ _ _ ih => ih h
    | eq2IfFalse _ _ _ _ _ => h

theorem mergeFromApart ∀ (current: Interval) (rest: List Interval)
    (some: List.All (interval => interval.start < interval.stop) [current, ..rest]):
    Apart (current.mergeFrom rest) :=
  match induct (current.mergeFrom rest) with
    | eq1 _ => (some.left, (), ())
    | eq2IfTrue one next more _ ih =>
      let (first, _, others) := some
      ih (Both arithmetic others)
    | eq2IfFalse one next more apart ih => (some.left, mergeFromAfter one.stop next more apart.read, ih some.right)

theorem allKept ∀ (busy: List Interval):
    List.All (interval => interval.start < interval.stop) (busy.filter (interval => !interval.isEmpty)) :=
  match busy with
    | [] => ()
    | [one, ..rest] =>
      match empty: one.isEmpty with
        | True => allKept rest
        | False => Both empty.read (allKept rest)

theorem mergeApart ∀ (busy: List Interval): Apart (Interval.merge busy) :=
  let kept := busy.filter (interval => !interval.isEmpty)
  let some: List.All (interval => interval.start < interval.stop) (kept.sortOn (.start)) :=
    List.allSortOn (.start) _ kept (allKept busy)
  match order: kept.sortOn (.start) with
    | [] => ()
    | [first, ..rest] => mergeFromApart first rest some

theorem gapsBefore ∀ (from until: Nat) (busy: List Interval) (m: Nat)
    (early: m < from):
    covered (Interval.gaps from until busy) m = False :=
  match induct (Interval.gaps from until busy) with
    | eq1IfTrue _ _ _ => cases
    | eq1IfFalse _ _ _ => byComputing
    | eq2IfTrue from until next rest _ ih => rewrite ih arithmetic then cases
    | eq2IfFalse from until next rest _ ih => ih arithmetic

theorem afterCovers ∀ (stop: Nat) (busy: List Interval) (m: Nat)
    (after: StartAfter stop busy)
    (apart: Apart busy)
    (early: m ≤ stop):
    covered busy m = False :=
  match busy with
    | [] => byComputing
    | [one, ..rest] =>
      let (some, next, others) := apart
      let late: stop < one.start := after
      rewrite afterCovers one.stop rest m next others arithmetic then
        (arithmetic: (one.start <= m && m < one.stop || False) = False)

theorem gapsComplement ∀ (from until: Nat) (busy: List Interval) (m: Nat)
    (apart: Apart busy)
    (late: from ≤ m)
    (early: m < until):
    covered (Interval.gaps from until busy) m = !covered busy m :=
  match induct (Interval.gaps from until busy) with
    | eq1IfTrue _ _ _ => cases
    | eq1IfFalse _ _ _ => cases
    | eq2IfTrue from until next rest gap ih =>
      let (some, after, others) := apart
      if ended: next.stop ≤ m then
        rewrite ih others arithmetic early then
          let inGap: (from <= m && m < Nat.min next.start until) = False := arithmetic
          let inNext: (next.start <= m && m < next.stop) = False := arithmetic
          rewrite inGap, inNext
      rewrite gapsBefore (Nat.max from next.stop) until rest m arithmetic,
          afterCovers next.stop rest m after others arithmetic then
        cases
    | eq2IfFalse from until next rest gap ih =>
      let (some, after, others) := apart
      if ended: next.stop ≤ m then
        rewrite ih others arithmetic early then
          let inNext: (next.start <= m && m < next.stop) = False := arithmetic
          rewrite inNext
      rewrite gapsBefore (Nat.max from next.stop) until rest m arithmetic,
          afterCovers next.stop rest m after others arithmetic then
        cases
