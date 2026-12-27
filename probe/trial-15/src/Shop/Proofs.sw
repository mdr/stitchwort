namespace Shop.Proofs

import Std (auto, Bool, Date, List, Nat, Result, Sql, Text, Void)
import Shop.Api (Api, Standing)
import Shop.Store (Bikes, Hired, Hires, Reminders, Shop, Staff)
import Shop.Store (..)
import Shop.Service (..)

--| Two hires have a day in common. Both ends of a hire are hired days.
def Hired.Meets (a b: Hired): Prop := (a.starts.days ≤ b.ends.days) = True ∧ (b.starts.days ≤ a.ends.days) = True

--| No two open hires of one bike have a day in common, and no two hires have one number.
type Sound (shop: Shop): Prop = {
  apart: ∀ (a b ∈ shop.hires) => a.standing = Open → b.standing = Open → a.bike = b.bike → a.Meets b → a = b,
  keyed: Hires.table.Keyed shop
}

--| An empty shop keeps the rule, so what follows isn't about nothing.
theorem emptySound: Sound ({ staff = [], bikes = [], hires = [], reminders = [] }: Shop) :=
  { apart = a none => Void.impossible none, keyed = byComputing }

theorem hiresKeep: Hires.table.Keeps Hires.table.Keyed := _ _ _ _ => auto

--| What an empty `inTheWay` says: no open hire of the bike has a day in common with these.
theorem noneInTheWay ∀ (shop: Shop) (bike: Nat) (starts ends: Date) (other: Hired)
    (none: (inTheWay bike starts ends).any.value shop = False)
    (there: other ∈ shop.hires)
    (open: other.standing = Open)
    (same: other.bike = bike)
    (early: (other.starts.days ≤ ends.days) = True)
    (late: (starts.days ≤ other.ends.days) = True):
    Void :=
  (inTheWay bike starts ends).notAny none there (
    Sql.isFinds .standing other open,
    rewrite Sql.atMostHoldsDate .starts ends other then early,
    rewrite Sql.atLeastHoldsDate .ends starts other then late,
    Sql.isFinds .bike other same,
    ()
  )

theorem isNotFinds ∀ (id: Nat) (hired: Hired):
    ((Sql.is id).on .id).holds hired = False → ((Sql.is id).not.on .id).holds hired = True :=
  match hired.id == id with
    | True => clash => clash.flipped
    | False => _ => byComputing

--| The same of `inTheWayOf`, for another hire than `id`.
theorem noneInTheWayOf ∀ (shop: Shop) (id bike: Nat) (starts ends: Date) (other: Hired)
    (none: (inTheWayOf id bike starts ends).any.value shop = False)
    (there: other ∈ shop.hires)
    (open: other.standing = Open)
    (same: other.bike = bike)
    (early: (other.starts.days ≤ ends.days) = True)
    (late: (starts.days ≤ other.ends.days) = True)
    (another: ((Sql.is id).on .id).holds other = False):
    Void :=
  (inTheWayOf id bike starts ends).notAny none there (
    Sql.isFinds .standing other open,
    rewrite Sql.atMostHoldsDate .starts ends other then early,
    rewrite Sql.atLeastHoldsDate .ends starts other then late,
    Sql.isFinds .bike other same,
    isNotFinds id other another,
    ()
  )

--| What `move` changes: that hire, if it is open.
theorem movedIs ∀ (id: Nat) (hired: Hired)
    (chosen: (((Sql.is id).on .id).and ((Sql.is Open).on .standing)).holds hired = True):
    hired.id = id ∧ hired.standing = Open :=
  let both := rewrite Sql.Condition.andHolds _ _ hired at chosen then chosen
  (Sql.isSound .id id hired (Bool.andLeft both), Sql.isSound .standing Open hired (Bool.andRight both))

--| An open hire that it leaves alone has another number.
theorem notMoved ∀ (id: Nat) (hired: Hired)
    (open: hired.standing = Open)
    (left: (((Sql.is id).on .id).and ((Sql.is Open).on .standing)).holds hired = False):
    ((Sql.is id).on .id).holds hired = False :=
  match its: ((Sql.is id).on .id).holds hired with
    | False => byComputing
    | True => rewrite Sql.Condition.andHolds _ _ hired, its, Sql.isFinds .standing hired open at left then left

theorem hireSound ∀ (shop after: Shop) (bike: Nat) (customer phone: Text) (starts ends: Date) (id: Nat)
    (before: Sound shop)
    (none: (inTheWay bike starts ends).any.value shop = False)
    (done: (hire bike customer phone starts ends).Allows shop (Ok (id, after))):
    Sound after :=
  {
    apart = rewrite (hire bike customer phone starts ends).savedIs shop id after done then
      (a inA b inB openA openB same meets =>
        match inA, inB with
          | Inl isA, Inl isB => rewrite <- isA, <- isB
          | Inl isNew, Inr old =>
            let (early, late) := meets
            Void.impossible
              (noneInTheWay shop bike starts ends b none old openB
                (rewrite <- isNew at same then same.flipped)
                (rewrite <- isNew at late then late)
                (rewrite <- isNew at early then early))
          | Inr old, Inl isNew =>
            let (early, late) := meets
            Void.impossible
              (noneInTheWay shop bike starts ends a none old openA
                (rewrite <- isNew at same then same)
                (rewrite <- isNew at early then early)
                (rewrite <- isNew at late then late))
          | Inr oldA, Inr oldB => before.apart a oldA b oldB openA openB same meets),
    keyed = hiresKeep.add before.keyed done
  }

--| Taking a bike back leaves fewer open hires, and the rest as they were.
theorem giveBackSound ∀ (id: Nat): (giveBack id).Keeps (shop => Sound shop) := shop after before done =>
  let old: ∀ (a ∈ after.hires) => a.standing = Open → a ∈ shop.hires :=
    rewrite (giveBack id).savedIs shop after done then
      (a inA openA =>
        match List.memMapIf _ _ _ a inA with
          | (old, _, Inl (_, same)) =>
            let clash := rewrite same at openA then openA
            cases
          | (old, there, Inr (_, same)) => rewrite same then there)
  {
    apart = a inA b inB openA openB => before.apart a (old a inA openA) b (old b inB openB) openA openB,
    keyed = hiresKeep.set before.keyed done
  }

--| New days that nothing else is on keep the rule.
theorem moveSound ∀ (shop after: Shop) (id: Nat) (hired: Hired) (starts ends: Date)
    (before: Sound shop)
    (there: hired ∈ shop.hires)
    (its: hired.id = id)
    (none: (inTheWayOf id hired.bike starts ends).any.value shop = False)
    (done: (move id starts ends).apply shop = Ok after):
    Sound after :=
  let its0: ∀ (old ∈ shop.hires) => (((Sql.is id).on .id).and ((Sql.is Open).on .standing)).holds old = True
    → old = hired :=
    old inOld chosen =>
      Hires.table.sameRow .id before.keyed inOld there
        ((movedIs id old chosen).left.trans its.flipped)
        byComputing
        byComputing
  {
    apart = rewrite (move id starts ends).savedIs shop after done then
      (a inA b inB openA openB same meets =>
        match List.memMapIf _ _ _ a inA, List.memMapIf _ _ _ b inB with
          | (a0, inA0, Inl (isA, sameA)), (b0, inB0, Inl (isB, sameB)) =>
            let one :=
              Hires.table.sameRow .id before.keyed inA0 inB0
                ((movedIs id a0 isA).left.trans (movedIs id b0 isB).left.flipped)
                byComputing
                byComputing
            rewrite sameA, sameB, one
          | (a0, inA0, Inl (isA, sameA)), (b0, inB0, Inr (notB, sameB)) =>
            let old := its0 a0 inA0 isA
            let (early, late) := rewrite sameA, sameB, old at meets then meets
            let openB0 := rewrite sameB at openB then openB
            Void.impossible
              (noneInTheWayOf shop id hired.bike starts ends b0 none inB0 openB0
                (rewrite sameA, sameB, old at same then same.flipped)
                late
                early
                (notMoved id b0 openB0 notB))
          | (a0, inA0, Inr (notA, sameA)), (b0, inB0, Inl (isB, sameB)) =>
            let old := its0 b0 inB0 isB
            let (early, late) := rewrite sameA, sameB, old at meets then meets
            let openA0 := rewrite sameA at openA then openA
            Void.impossible
              (noneInTheWayOf shop id hired.bike starts ends a0 none inA0 openA0
                (rewrite sameA, sameB, old at same then same)
                early
                late
                (notMoved id a0 openA0 notA))
          | (a0, inA0, Inr (_, sameA)), (b0, inB0, Inr (_, sameB)) =>
            before.apart a (rewrite sameA then inA0) b (rewrite sameB then inB0) openA openB same meets),
    keyed = hiresKeep.setThat before.keyed done
  }

--| A hire that is over is still over.
@[noReceiver]
def OverIn (id: Nat) (shop: Shop): Prop := ∃ (hired ∈ shop.hires) => hired.id = id ∧ hired.standing = Returned

theorem hireBack ∀ (gone: Nat) (shop after: Shop) (bike: Nat) (customer phone: Text) (starts ends: Date) (id: Nat)
    (before: OverIn gone shop) (done: (hire bike customer phone starts ends).Allows shop (Ok (id, after))):
    OverIn gone after :=
  let (hired, there, its, over) := before
  rewrite (hire bike customer phone starts ends).savedIs shop id after done then (hired, Inr there, its, over)

theorem giveBackBack ∀ (gone id: Nat): (giveBack id).Keeps (OverIn gone) := shop after before done =>
  let (hired, there, its, over) := before
  rewrite (giveBack id).savedIs shop after done then
    let change := (r: Hired) =>
      if ((Sql.is id).on (.id)).holds r then Sql.Change.all [Sql.to .standing Returned] r else r
    let same: change hired = hired := match hired.id == id with
      | True => rewrite <- over
      | False => byComputing
    (hired, rewrite <- same then List.memMap _ hired there change, its, over)

--| New days are only for an open hire, so one that is over keeps its own.
theorem moveBack ∀ (gone id: Nat) (starts ends: Date): (move id starts ends).Keeps (OverIn gone) :=
  shop after before done =>
    let (hired, there, its, over) := before
    rewrite (move id starts ends).savedIs shop after done then
      let chosen := ((Sql.is id).on (.id)).and ((Sql.is Open).on (.standing))
      let change := (r: Hired) =>
        if chosen.holds r then Sql.Change.all [Sql.to .starts starts, Sql.to .ends ends] r else r
      let same: change hired = hired := match hired.id == id with
        | True => rewrite over
        | False => byComputing
      (hired, rewrite <- same then List.memMap _ hired there change, its, over)
