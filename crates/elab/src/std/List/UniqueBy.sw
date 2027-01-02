--| Lemmas that `List.minUniqueBy` and `List.maxUniqueBy` agree with `List.minAllBy` and
--| `List.maxAllBy`: kept apart from the membership lemmas so a program that imports
--| `Map` (whose files load `Membership.sw`) does not check them.

-- `List.minUniqueBy` folds with the best element so far and whether it is
-- alone with its key. For the elements `pre` seen so far, `List.MinUniqueByInv`
-- says the best is a member of `pre` with a key at most every member's, and
-- is flagged unique just when `List.minAllBy`'s filter keeps only it.

--| A list with a member, followed by one more element, isn't just that member.
theorem List.appendSingletonNotSingle ∀ (xs: List a) (y b: a) (m: b ∈ xs) (h: List.append xs [y] = [b]): Void :=
  match xs, m with
    | [], member => member.impossible
    | [c, ..rest], member =>
      let tail: List.append rest [y] = [] := Eq.cong (.drop 1) h
      List.appendNotNilRight rest [y] (List.consNotNil y []) tail

--| Folding with `List.minUniqueByStep` follows `List.minByStep` on the best element.
theorem List.foldMinUniqueByFst ∀ [auto ord: Ord b] (f: a → b) (ys: List a) (state: Pair a Bool):
    (List.foldLeft ys state (List.minUniqueByStep f)).fst = List.foldLeft ys state.fst (List.minByStep f) :=
  match ys with
    | [] => byComputing
    | [y, ..rest] =>
      match order: Ord.compare (f state.fst) (f y) with
        | Greater => List.foldMinUniqueByFst f rest (MkPair y True)
        | Equal => List.foldMinUniqueByFst f rest (MkPair state.fst False)
        | Less => List.foldMinUniqueByFst f rest state

--| The invariant of `List.minUniqueByStep`'s fold over the elements `pre` seen so far.
def List.MinUniqueByInv [auto ord: Ord b] (pre: List a) (f: a → b) (state: Pair a Bool): Prop :=
  (state.fst ∈ pre)
    ∧ (∀ (z ∈ pre) => f state.fst <= f z)
    ∧ ((state.snd = True) ↔ (List.filter pre (z => List.minAllByKeep f state.fst z) = [state.fst]))

--| One more element keeps the invariant of `List.minUniqueByStep`'s fold.
theorem List.minUniqueByStepInv ∀ [auto ord: Ord b] (f: a → b) (pre: List a) (state: Pair a Bool) (y: a)
    (inv: List.MinUniqueByInv pre f state):
    List.MinUniqueByInv (List.append pre [y]) f (List.minUniqueByStep f state y) :=
  let (Both inPre (Both least flag)) := inv
  match order: Ord.compare (f state.fst) (f y) with
    | Greater =>
      let flipped: Ord.compare (f y) (f state.fst) = Less := rewrite order at ord.flip (f state.fst) (f y)
      let below: f y < f state.fst := ord.lessThanOf (f y) (f state.fst) flipped
      let belowAll: ∀ (z ∈ pre) => f y < f z := z member =>
        Ord.lessLeTrans (f y) (f state.fst) (f z) below (least z member)
      let dropped: List.filter pre (z => List.minAllByKeep f y z) = [] :=
        List.filterNone (z => List.minAllByKeep f y z) pre (z member => List.minAllByKeepNot f y z (belowAll z member))
      let kept: List.minAllByKeep f y y = True := List.minAllByKeepOf f y y (Ord.leRefl (f y))
      let only: List.filter (List.append pre [y]) (z => List.minAllByKeep f y z) = [y] :=
        rewrite List.filterAppend pre [y] (z => List.minAllByKeep f y z),
            dropped,
            List.filterKeep [] (z => List.minAllByKeep f y z) y kept
      Both
        (List.memAppendRight y pre [y] (Inl byComputing))
        (Both
          (z member =>
            match List.memAppendElim z pre [y] member with
              | Inl inPrefix => Ord.lessLe (f y) (f z) (belowAll z inPrefix)
              | Inr (Inl same) => rewrite Eq.flipped same then Ord.leRefl (f y)
              | Inr (Inr gone) => gone.impossible)
          { forward = h => only, backward = h => byComputing })
    | Equal =>
      let flipped: Ord.compare (f y) (f state.fst) = Equal := rewrite order at ord.flip (f state.fst) (f y)
      let yLe: f y <= f state.fst :=
        ord.lessEqOf (f y) (f state.fst) (greater => Ordering.equalNotGreater (Eq.trans flipped.flipped greater))
      let bLe: f state.fst <= f y :=
        ord.lessEqOf (f state.fst) (f y) (greater => Ordering.equalNotGreater (Eq.trans order.flipped greater))
      let kept: List.minAllByKeep f state.fst y = True := List.minAllByKeepOf f state.fst y yLe
      let keptSelf: List.minAllByKeep f state.fst state.fst = True :=
        List.minAllByKeepOf f state.fst state.fst (Ord.leRefl (f state.fst))
      let held: state.fst ∈ List.filter pre (z => List.minAllByKeep f state.fst z) :=
        List.memFilterIntro pre (z => List.minAllByKeep f state.fst z) inPre keptSelf
      Both
        (List.memAppendLeft state.fst pre [y] inPre)
        (Both
          (z member =>
            match List.memAppendElim z pre [y] member with
              | Inl inPrefix => least z inPrefix
              | Inr (Inl same) => rewrite Eq.flipped same then bLe
              | Inr (Inr gone) => gone.impossible)
          {
            forward = h => (Bool.falseNotTrue h).impossible,
            backward = h =>
              (List.appendSingletonNotSingle
                (List.filter pre (z => List.minAllByKeep f state.fst z))
                y
                state.fst
                held
                (rewrite <- List.filterKeep [] (z => List.minAllByKeep f state.fst z) y kept,
                    <- List.filterAppend pre [y] (z => List.minAllByKeep f state.fst z) then
                  h)).impossible
          })
    | Less =>
      let above: f state.fst < f y := ord.lessThanOf (f state.fst) (f y) order
      let dropped: List.minAllByKeep f state.fst y = False := List.minAllByKeepNot f state.fst y above
      Both
        (List.memAppendLeft state.fst pre [y] inPre)
        (Both
          (z member =>
            match List.memAppendElim z pre [y] member with
              | Inl inPrefix => least z inPrefix
              | Inr (Inl same) => rewrite Eq.flipped same then Ord.lessLe (f state.fst) (f y) above
              | Inr (Inr gone) => gone.impossible)
          (rewrite List.filterAppend pre [y] (z => List.minAllByKeep f state.fst z),
              List.filterSkip [] (z => List.minAllByKeep f state.fst z) y dropped,
              List.appendNil (List.filter pre (z => List.minAllByKeep f state.fst z)) then
            flag))

--| The whole fold keeps the invariant.
theorem List.foldMinUniqueByInv ∀ [auto ord: Ord b] (f: a → b) (ys pre: List a) (state: Pair a Bool)
    (inv: List.MinUniqueByInv pre f state):
    List.MinUniqueByInv (List.append pre ys) f (List.foldLeft ys state (List.minUniqueByStep f)) :=
  match ys with
    | [] => rewrite List.appendNil pre then inv
    | [y, ..rest] =>
      let next :=
        List.foldMinUniqueByInv f rest
          (List.append pre [y])
          (List.minUniqueByStep f state y)
          (List.minUniqueByStepInv f pre state y inv)
      rewrite List.appendAssoc pre [y] rest at next then next

--| The answer of `List.minUniqueBy` from a final fold state is `Some x` just when the state is flagged unique and holds `x`.
theorem List.minUniqueByResultSome ∀ (state: Pair a Bool) (x: a):
    (List.minUniqueByResult state = Some x) ↔ ((state.snd = True) ∧ (state.fst = x)) :=
  match t: state.snd with
    | True => { forward = h => Both t (Option.someInjective h), backward = (Both flagged same) => rewrite same }
    | False => {
      forward = h => (Option.noneNotSome x h).impossible,
      backward = (Both flagged same) => (Bool.falseNotTrue (Eq.trans t.flipped flagged)).impossible
    }

--| `List.minUniqueBy` finds an element just when `List.minAllBy` holds only that element.
theorem List.minUniqueByAllBy ∀ [auto ord: Ord b] (xs: List a) (f: a → b) (x: a):
    (List.minUniqueBy xs f = Some x) ↔ (List.minAllBy xs f = [x]) :=
  match xs with
    | [] => {
      forward = h => (Option.noneNotSome x h).impossible,
      backward = h => (List.consNotNil x [] h.flipped).impossible
    }
    | [s, ..ys] =>
      let start: List.MinUniqueByInv [s] f (MkPair s True) :=
        Both
          (Inl byComputing)
          (Both
            (z member =>
              match member with
                | Inl same => rewrite Eq.flipped same then Ord.leRefl (f s)
                | Inr gone => gone.impossible)
            {
              forward = h =>
                List.filterKeep [] (z => List.minAllByKeep f s z) s (List.minAllByKeepOf f s s (Ord.leRefl (f s))),
              backward = h => byComputing
            })
      let (Both inFinal (Both leastFinal flagFinal)) := List.foldMinUniqueByInv f ys [s] (MkPair s True) start
      let final := List.foldLeft ys (MkPair s True) (List.minUniqueByStep f)
      let sameBest: final.fst = List.foldLeft ys s (List.minByStep f) := List.foldMinUniqueByFst f ys (MkPair s True)
      let allEq: List.minAllBy [s, ..ys] f = List.filter [s, ..ys] (z => List.minAllByKeep f final.fst z) :=
        rewrite <- sameBest
      let held: final.fst ∈ List.filter [s, ..ys] (z => List.minAllByKeep f final.fst z) :=
        List.memFilterIntro
          [s, ..ys]
          (z => List.minAllByKeep f final.fst z)
          inFinal
          (List.minAllByKeepOf f final.fst final.fst (Ord.leRefl (f final.fst)))
      {
        forward = h =>
          let (Both unique same) := (List.minUniqueByResultSome final x).forward h
          rewrite allEq, <- same then flagFinal.forward unique,
        backward = h =>
          let only: List.filter [s, ..ys] (z => List.minAllByKeep f final.fst z) = [x] := rewrite <- allEq then h
          let heldOnly: final.fst ∈ [x] := rewrite only at held
          let same: final.fst = x := match heldOnly with
            | Inl isX => isX.flipped
            | Inr gone => gone.impossible
          (List.minUniqueByResultSome final x).backward (Both (flagFinal.backward (rewrite only, same)) same)
      }

--| Folding with `List.maxUniqueByStep` follows `List.maxByStep` on the best element.
theorem List.foldMaxUniqueByFst ∀ [auto ord: Ord b] (f: a → b) (ys: List a) (state: Pair a Bool):
    (List.foldLeft ys state (List.maxUniqueByStep f)).fst = List.foldLeft ys state.fst (List.maxByStep f) :=
  match ys with
    | [] => byComputing
    | [y, ..rest] =>
      match order: Ord.compare (f state.fst) (f y) with
        | Less => List.foldMaxUniqueByFst f rest (MkPair y True)
        | Equal => List.foldMaxUniqueByFst f rest (MkPair state.fst False)
        | Greater => List.foldMaxUniqueByFst f rest state

--| The invariant of `List.maxUniqueByStep`'s fold over the elements `pre` seen so far.
def List.MaxUniqueByInv [auto ord: Ord b] (pre: List a) (f: a → b) (state: Pair a Bool): Prop :=
  (state.fst ∈ pre)
    ∧ (∀ (z ∈ pre) => f z <= f state.fst)
    ∧ ((state.snd = True) ↔ (List.filter pre (z => List.maxAllByKeep f state.fst z) = [state.fst]))

--| One more element keeps the invariant of `List.maxUniqueByStep`'s fold.
theorem List.maxUniqueByStepInv ∀ [auto ord: Ord b] (f: a → b) (pre: List a) (state: Pair a Bool) (y: a)
    (inv: List.MaxUniqueByInv pre f state):
    List.MaxUniqueByInv (List.append pre [y]) f (List.maxUniqueByStep f state y) :=
  let (Both inPre (Both least flag)) := inv
  match order: Ord.compare (f state.fst) (f y) with
    | Less =>
      let above: f state.fst < f y := ord.lessThanOf (f state.fst) (f y) order
      let belowAll: ∀ (z ∈ pre) => f z < f y := z member =>
        Ord.leLessTrans (f z) (f state.fst) (f y) (least z member) above
      let dropped: List.filter pre (z => List.maxAllByKeep f y z) = [] :=
        List.filterNone (z => List.maxAllByKeep f y z) pre (z member => List.maxAllByKeepNot f y z (belowAll z member))
      let kept: List.maxAllByKeep f y y = True := List.maxAllByKeepOf f y y (Ord.leRefl (f y))
      let only: List.filter (List.append pre [y]) (z => List.maxAllByKeep f y z) = [y] :=
        rewrite List.filterAppend pre [y] (z => List.maxAllByKeep f y z),
            dropped,
            List.filterKeep [] (z => List.maxAllByKeep f y z) y kept
      Both
        (List.memAppendRight y pre [y] (Inl byComputing))
        (Both
          (z member =>
            match List.memAppendElim z pre [y] member with
              | Inl inPrefix => Ord.lessLe (f z) (f y) (belowAll z inPrefix)
              | Inr (Inl same) => rewrite Eq.flipped same then Ord.leRefl (f y)
              | Inr (Inr gone) => gone.impossible)
          { forward = h => only, backward = h => byComputing })
    | Equal =>
      let flipped: Ord.compare (f y) (f state.fst) = Equal := rewrite order at ord.flip (f state.fst) (f y)
      let yLe: f y <= f state.fst :=
        ord.lessEqOf (f y) (f state.fst) (greater => Ordering.equalNotGreater (Eq.trans flipped.flipped greater))
      let bLe: f state.fst <= f y :=
        ord.lessEqOf (f state.fst) (f y) (greater => Ordering.equalNotGreater (Eq.trans order.flipped greater))
      let kept: List.maxAllByKeep f state.fst y = True := List.maxAllByKeepOf f state.fst y bLe
      let keptSelf: List.maxAllByKeep f state.fst state.fst = True :=
        List.maxAllByKeepOf f state.fst state.fst (Ord.leRefl (f state.fst))
      let held: state.fst ∈ List.filter pre (z => List.maxAllByKeep f state.fst z) :=
        List.memFilterIntro pre (z => List.maxAllByKeep f state.fst z) inPre keptSelf
      Both
        (List.memAppendLeft state.fst pre [y] inPre)
        (Both
          (z member =>
            match List.memAppendElim z pre [y] member with
              | Inl inPrefix => least z inPrefix
              | Inr (Inl same) => rewrite Eq.flipped same then yLe
              | Inr (Inr gone) => gone.impossible)
          {
            forward = h => (Bool.falseNotTrue h).impossible,
            backward = h =>
              (List.appendSingletonNotSingle
                (List.filter pre (z => List.maxAllByKeep f state.fst z))
                y
                state.fst
                held
                (rewrite <- List.filterKeep [] (z => List.maxAllByKeep f state.fst z) y kept,
                    <- List.filterAppend pre [y] (z => List.maxAllByKeep f state.fst z) then
                  h)).impossible
          })
    | Greater =>
      let flipped: Ord.compare (f y) (f state.fst) = Less := rewrite order at ord.flip (f state.fst) (f y)
      let below: f y < f state.fst := ord.lessThanOf (f y) (f state.fst) flipped
      let dropped: List.maxAllByKeep f state.fst y = False := List.maxAllByKeepNot f state.fst y below
      Both
        (List.memAppendLeft state.fst pre [y] inPre)
        (Both
          (z member =>
            match List.memAppendElim z pre [y] member with
              | Inl inPrefix => least z inPrefix
              | Inr (Inl same) => rewrite Eq.flipped same then Ord.lessLe (f y) (f state.fst) below
              | Inr (Inr gone) => gone.impossible)
          (rewrite List.filterAppend pre [y] (z => List.maxAllByKeep f state.fst z),
              List.filterSkip [] (z => List.maxAllByKeep f state.fst z) y dropped,
              List.appendNil (List.filter pre (z => List.maxAllByKeep f state.fst z)) then
            flag))

--| The whole fold keeps the invariant.
theorem List.foldMaxUniqueByInv ∀ [auto ord: Ord b] (f: a → b) (ys pre: List a) (state: Pair a Bool)
    (inv: List.MaxUniqueByInv pre f state):
    List.MaxUniqueByInv (List.append pre ys) f (List.foldLeft ys state (List.maxUniqueByStep f)) :=
  match ys with
    | [] => rewrite List.appendNil pre then inv
    | [y, ..rest] =>
      let next :=
        List.foldMaxUniqueByInv f rest
          (List.append pre [y])
          (List.maxUniqueByStep f state y)
          (List.maxUniqueByStepInv f pre state y inv)
      rewrite List.appendAssoc pre [y] rest at next then next

--| The answer of `List.maxUniqueBy` from a final fold state is `Some x` just when the state is flagged unique and holds `x`.
theorem List.maxUniqueByResultSome ∀ (state: Pair a Bool) (x: a):
    (List.maxUniqueByResult state = Some x) ↔ ((state.snd = True) ∧ (state.fst = x)) :=
  match t: state.snd with
    | True => { forward = h => Both t (Option.someInjective h), backward = (Both flagged same) => rewrite same }
    | False => {
      forward = h => (Option.noneNotSome x h).impossible,
      backward = (Both flagged same) => (Bool.falseNotTrue (Eq.trans t.flipped flagged)).impossible
    }

--| `List.maxUniqueBy` finds an element just when `List.maxAllBy` holds only that element.
theorem List.maxUniqueByAllBy ∀ [auto ord: Ord b] (xs: List a) (f: a → b) (x: a):
    (List.maxUniqueBy xs f = Some x) ↔ (List.maxAllBy xs f = [x]) :=
  match xs with
    | [] => {
      forward = h => (Option.noneNotSome x h).impossible,
      backward = h => (List.consNotNil x [] h.flipped).impossible
    }
    | [s, ..ys] =>
      let start: List.MaxUniqueByInv [s] f (MkPair s True) :=
        Both
          (Inl byComputing)
          (Both
            (z member =>
              match member with
                | Inl same => rewrite Eq.flipped same then Ord.leRefl (f s)
                | Inr gone => gone.impossible)
            {
              forward = h =>
                List.filterKeep [] (z => List.maxAllByKeep f s z) s (List.maxAllByKeepOf f s s (Ord.leRefl (f s))),
              backward = h => byComputing
            })
      let (Both inFinal (Both leastFinal flagFinal)) := List.foldMaxUniqueByInv f ys [s] (MkPair s True) start
      let final := List.foldLeft ys (MkPair s True) (List.maxUniqueByStep f)
      let sameBest: final.fst = List.foldLeft ys s (List.maxByStep f) := List.foldMaxUniqueByFst f ys (MkPair s True)
      let allEq: List.maxAllBy [s, ..ys] f = List.filter [s, ..ys] (z => List.maxAllByKeep f final.fst z) :=
        rewrite <- sameBest
      let held: final.fst ∈ List.filter [s, ..ys] (z => List.maxAllByKeep f final.fst z) :=
        List.memFilterIntro
          [s, ..ys]
          (z => List.maxAllByKeep f final.fst z)
          inFinal
          (List.maxAllByKeepOf f final.fst final.fst (Ord.leRefl (f final.fst)))
      {
        forward = h =>
          let (Both unique same) := (List.maxUniqueByResultSome final x).forward h
          rewrite allEq, <- same then flagFinal.forward unique,
        backward = h =>
          let only: List.filter [s, ..ys] (z => List.maxAllByKeep f final.fst z) = [x] := rewrite <- allEq then h
          let heldOnly: final.fst ∈ [x] := rewrite only at held
          let same: final.fst = x := match heldOnly with
            | Inl isX => isX.flipped
            | Inr gone => gone.impossible
          (List.maxUniqueByResultSome final x).backward (Both (flagFinal.backward (rewrite only, same)) same)
      }
