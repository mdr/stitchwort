-- What a list read a page at a time has: every row of the whole, once, in
-- its order, when nothing changes in between.

--| An order that a cursor can go on from: what the cursor keeps of a row
--| gives the row's place in the order back. The library's orders all are
--| ([`Sql.Expr.ascendingResumes`], [`Sql.ByCodePoint.ascendingResumes`]).
type Sql.Order.Resumes (row: Type) (order: Sql.Order row): Prop = {
  back: ∀ (r: row) => order.placeKept r = Some (order.rank r)
}

theorem Sql.Expr.onwardBack ∀ [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (expr: Sql.Expr row a)
    (down: Bool) (r: row):
    ((expr.onward down).read ((expr.onward down).text r)).map .rank
      = Some (Sql.Ranked.place down (expr.column.get r)) :=
  rewrite stored.back (expr.column.get r)

--| Smallest first can be gone on from.
theorem Sql.Expr.ascendingResumes ∀ [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (expr: Sql.Expr row a):
    Sql.Order.Resumes row expr.ascending :=
  { back = expr.onwardBack False }

--| Greatest first can be gone on from.
theorem Sql.Expr.descendingResumes ∀ [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] (expr: Sql.Expr row a):
    Sql.Order.Resumes row expr.descending :=
  { back = expr.onwardBack True }

--| The first by code point first can be gone on from.
theorem Sql.ByCodePoint.ascendingResumes ∀ (by: Sql.ByCodePoint row a): Sql.Order.Resumes row by.ascending :=
  { back = (r => byComputing) }

--| The last by code point first can be gone on from.
theorem Sql.ByCodePoint.descendingResumes ∀ (by: Sql.ByCodePoint row a): Sql.Order.Resumes row by.descending :=
  { back = (r => byComputing) }

--| Rows in an order that a cursor can go on from: the steps read back from
--| what a cursor keeps of a row are at the row's place. It is made as the
--| order is, [`Sql.From.orderedResumes`] and then [`Sql.Ordered.thenByResumes`].
type Sql.Ordered.Resumes (db: Type) (row: Type) (out: Type) (ordered: Sql.Ordered db row out): Prop = {
  some: ordered.onwards.isEmpty = False,
  back: ∀ (r: row) => (Sql.Onward.places ordered.onwards (ordered.kept r)).map (steps => steps.map (.snd.rank))
    = Some (ordered.rank r)
}

--| Steps of one more column: read back where the first ones and it are.
theorem Sql.Onward.placesThen ∀ (onwards: List (Option (Sql.Onward row))) (r: row) (last: Option (Sql.Onward row))
    (ranks: List (Int, List Int)) (rank: (Int, List Int))
    (before: (Sql.Onward.places onwards (onwards.map (onward => Sql.Onward.kept onward r))).map (steps =>
      steps.map (.snd.rank))
      = Some ranks)
    (here: (Sql.Onward.places [last] [Sql.Onward.kept last r]).map (steps => steps.map (.snd.rank)) = Some [rank]):
    (Sql.Onward.places (onwards ++ [last]) ((onwards ++ [last]).map (onward => Sql.Onward.kept onward r))).map (steps =>
      steps.map (.snd.rank))
      = Some (ranks ++ [rank]) :=
  match onwards with
    | [] =>
      let none: [] = ranks := Option.someInjective before
      rewrite <- none then here
    | [Some onward, ..rest] =>
      match read: onward.read (onward.text r), later: Sql.Onward.places rest
        (rest.map (onward => Sql.Onward.kept onward r)) with
        | Some place, Some steps =>
          let more := Sql.Onward.placesThen rest r last (steps.map (.snd.rank)) rank (rewrite later) here
          let these: [place.rank, ..steps.map (.snd.rank)] = ranks := Option.someInjective before
          match all: Sql.Onward.places (rest ++ [last]) ((rest ++ [last]).map (onward => Sql.Onward.kept onward r)) with
            | Some whole =>
              let same := Option.someInjective more
              rewrite <- these, same

--| One column by itself: its step is where the row is.
theorem Sql.Order.placesOne ∀ (order: Sql.Order row) (r: row)
    (back: order.placeKept r = Some (order.rank r)):
    (Sql.Onward.places [order.onward] [Sql.Onward.kept order.onward r]).map (steps => steps.map (.snd.rank))
      = Some [order.rank r] :=
  match own: order.onward with
    | Some onward =>
      match read: onward.read (onward.text r) with
        | Some place => rewrite Option.someInjective back

--| Rows in one order that can be gone on from.
theorem Sql.From.orderedResumes ∀ (from: Sql.From db row) (order: Sql.Order row)
    (resumes: Sql.Order.Resumes row order):
    Sql.Ordered.Resumes db row row (from.ordered order) :=
  { some = byComputing, back = (r => order.placesOne r (resumes.back r)) }

--| And in one more, if it too can be gone on from.
theorem Sql.Ordered.thenByResumes ∀ (ordered: Sql.Ordered db row out) (order: Sql.Order row)
    (before: Sql.Ordered.Resumes db row out ordered)
    (resumes: Sql.Order.Resumes row order):
    Sql.Ordered.Resumes db row out (ordered.thenBy order) :=
  {
    some = (match ordered.onwards with | [] | [_, .._] => byComputing),
    back = (r =>
      Sql.Onward.placesThen ordered.onwards r order.onward
        (ordered.rank r)
        (order.rank r)
        (before.back r)
        (order.placesOne r (resumes.back r)))
  }

--| A cursor made of a row is read back as steps to the row's place.
theorem Sql.Ordered.stepsBack ∀ (ordered: Sql.Ordered db row out)
    (resumes: Sql.Ordered.Resumes db row out ordered) (last: row):
    ∃ (steps: List (Sql.Onward row, Sql.Place)) => ordered.steps (ordered.cursor last) = Some steps
      ∧ steps.map (.snd.rank) = ordered.rank last :=
  let texts := [Some ordered.mark, ..ordered.kept last]
  let read: Json.decodeText [a := List (Option Text)] (Json.encodeText texts) = Ok texts :=
    (Json.faithfulList (Json.faithfulOption Json.faithfulText)).textReadBack texts byComputing byComputing byComputing
  let some := resumes.some
  let kept: (ordered.kept last).isEmpty = False := match ordered.onwards with | [_, .._] => byComputing
  let back := resumes.back last
  match all: Sql.Onward.places ordered.onwards (ordered.kept last) with
    | Some steps => Witness steps (Both (rewrite read, DecEq.refl ordered.mark, kept, all) (Option.someInjective back))

--| Of rows in order, no two level, those after one of them are the ones that
--| follow it.
theorem Sql.Ordered.afterSorted ∀ (ordered: Sql.Ordered db row out) (front: List row) (last: row) (rest: List row)
    (sorted: List.Sorted ordered.inOrder (front ++ [last, ..rest]))
    (apart: List.Distinct ((front ++ [last, ..rest]).map ordered.rank)):
    (front ++ [last, ..rest]).filter (ordered.isAfter (ordered.rank last)) = rest :=
  let trans := (a b c: row) (first: ordered.inOrder a b = True) (second: ordered.inOrder b c = True) =>
    Ord.isLessEqTrans (ordered.rank a) (ordered.rank b) (ordered.rank c) first second
  match front with
    | [] =>
      let all: rest.filter (ordered.isAfter (ordered.rank last)) = rest := List.filterAll _ _ (r inRest =>
        match back: ordered.inOrder r last with
          | False => byComputing
          | True =>
            let level :=
              Ord.isLessEqAntisymm
                (ordered.rank last)
                (ordered.rank r)
                (List.sortedHeadLe ordered.inOrder trans last r rest sorted inRest)
                back
            (apart.left (rewrite level then List.memMapIntro rest r inRest ordered.rank)).impossible)
      rewrite Ord.compareSelf (ordered.rank last), all
    | [first, ..front] =>
      let there: last ∈ front ++ [last, ..rest] := List.memAppendRight last front [last, ..rest] (Inl byComputing)
      let before: ordered.inOrder first last = True :=
        List.sortedHeadLe ordered.inOrder trans first last (front ++ [last, ..rest]) sorted there
      let later := ordered.afterSorted front last rest sorted.right apart.right
      rewrite before, later

--| After the last row that was read come the rows that would have come next,
--| in every order a database may give the whole in: no row is missed and none
--| is seen twice. `apart` says that no two rows are level, which an order that
--| ends in the table's key gives.
theorem Sql.Ordered.afterRest ∀ (ordered: Sql.Ordered db row out)
    (resumes: Sql.Ordered.Resumes db row out ordered)
    (state: db) (front: List row) (last: row) (rest: List row)
    (apart: List.Distinct ((ordered.rows state).map ordered.rank))
    (whole: ordered.AllowsWhole state (front ++ [last, ..rest])):
    ∃ (steps: List (Sql.Onward row, Sql.Place)) => ordered.after (ordered.cursor last) = Some (ordered.beyond steps)
      ∧ (ordered.beyond steps).AllowsWhole state rest :=
  match ordered.stepsBack resumes last with
    | Witness steps (Both read level) =>
      let these :=
        ordered.afterSorted front last rest whole.right (List.distinctMapPerm _ ordered.rank _ whole.left apart)
      let perm: List.Perm rest ((ordered.rows state).filter (ordered.isAfter (steps.map (.snd.rank)))) := p =>
        calc List.occurrences rest p
          _ = List.occurrences ((front ++ [last, ..rest]).filter (ordered.isAfter (ordered.rank last))) p :=
            rewrite these
          _ = List.occurrences (front ++ [last, ..rest]) (r => p r ∧ ordered.isAfter (ordered.rank last) r) :=
            List.occurrencesFilter _ _ p
          _ = List.occurrences (ordered.rows state) (r => p r ∧ ordered.isAfter (ordered.rank last) r) := whole.left _
          _ = List.occurrences ((ordered.rows state).filter (ordered.isAfter (ordered.rank last))) p :=
            (List.occurrencesFilter _ _ p).flipped
          _ = List.occurrences ((ordered.rows state).filter (ordered.isAfter (steps.map (.snd.rank)))) p :=
            rewrite level
      Witness steps
        (Both
          (rewrite read)
          (Both perm
            (List.sortedSuffix ordered.inOrder [last] rest (List.sortedSuffix ordered.inOrder front _ whole.right))))

--| Two orders of the same rows are one, where no two rows are level.
theorem Sql.Ordered.sortedSame ∀ [auto eq: DecEq row] (ordered: Sql.Ordered db row out) (first second: List row)
    (sorted: List.Sorted ordered.inOrder first)
    (sortedToo: List.Sorted ordered.inOrder second)
    (same: List.Perm first second)
    (apart: List.Distinct (first.map ordered.rank)):
    first = second :=
  let trans := (a b c: row) (first: ordered.inOrder a b = True) (second: ordered.inOrder b c = True) =>
    Ord.isLessEqTrans (ordered.rank a) (ordered.rank b) (ordered.rank c) first second
  match first, second with
    | [], [] => byComputing
    | [], [_, ..ys] => (Nat.zeroNotSucc ys.length (List.permLength _ _ same)).impossible
    | [_, ..xs], [] => (Nat.succNotZero xs.length (List.permLength _ _ same)).impossible
    | [x, ..xs], [y, ..ys] =>
      let head: x = y := match List.memPermElim _ _ (List.permSym _ _ same) y (Inl byComputing) with
        | Inl is => is
        | Inr inXs =>
          match List.memPermElim _ _ same x (Inl byComputing) with
            | Inl is => is.flipped
            | Inr inYs =>
              let level :=
                Ord.isLessEqAntisymm
                  (ordered.rank x)
                  (ordered.rank y)
                  (List.sortedHeadLe ordered.inOrder trans x y xs sorted inXs)
                  (List.sortedHeadLe ordered.inOrder trans y x ys sortedToo inYs)
              (apart.left (rewrite level then List.memMapIntro xs y inXs ordered.rank)).impossible
      let left: List.Perm xs ys := p =>
        let all := same p
        rewrite List.occurrencesCons xs x p, List.occurrencesCons ys y p, head at all then arithmetic
      rewrite head, ordered.sortedSame xs ys sorted.right sortedToo.right left apart.right

--| Where no two rows are level a database has one order to give the whole in,
--| the model's.
theorem Sql.Ordered.wholeIs ∀ [auto eq: DecEq row] (ordered: Sql.Ordered db row out) (state: db) (whole: List row)
    (apart: List.Distinct ((ordered.rows state).map ordered.rank)) (allowed: ordered.AllowsWhole state whole):
    whole = ordered.whole state :=
  let model := ordered.wholeAllowed state
  ordered.sortedSame whole
    (ordered.whole state)
    allowed.right
    model.right
    (List.permTrans _ _ _ allowed.left (List.permSym _ _ model.left))
    (List.distinctMapPerm _ ordered.rank _ allowed.left apart)

--| No two rows are level in an order that tells their keys apart, where no
--| two rows have one key: what [`Sql.Ordered.pagesAreAll`] asks for as
--| `apart`. `tells` is short for an order that ends in the key.
theorem Sql.Ordered.apartByKey ∀ (ordered: Sql.Ordered db row out) (key: row → k) (rows: List row)
    (tells: ∀ (first second: row) => ordered.rank first = ordered.rank second → key first = key second)
    (apart: List.Distinct (rows.map key)):
    List.Distinct (rows.map ordered.rank) :=
  match rows with
    | [] => Trivial
    | [first, ..rest] =>
      Both
        (level =>
          match List.memMapElim ordered.rank (ordered.rank first) rest level with
            | Witness second (Both member same) =>
              (apart.left (rewrite <- tells second first same then List.memMapIntro rest second member key)).impossible)
        (ordered.apartByKey key rest tells apart.right)

--| A filter that may be left out leaves no two rows with one key where there
--| were none.
theorem Sql.Query.whereGivenKeys ∀ (query: Sql.Query db row) (of: FieldOf row a) (check: b → Sql.Test a)
    (value: Option b) (key: row → k) (state: db)
    (apart: List.Distinct ((query.rows state).map key)):
    List.Distinct (((query.whereGiven of check value).rows state).map key) :=
  match value with
    | None => apart
    | Some value => List.distinctMapFilter (query.rows state) key ((check value).on of).holds apart

--| The pages one after another are the whole list, each row once and in its
--| order, whatever the size of a page, when nothing changes in between. The
--| list may be in any order whose columns can be gone on from (`resumes`) and
--| that leaves no two rows level (`apart`), as one that ends in the table's
--| key does. `enough` is that as many pages may be read as there are rows.
--|
--| It is about the model's answers. A database gives the same ones: each page
--| has one answer it may give ([`Sql.Ordered.wholeIs`]).
--|
--| The proof is by induction on `most`. A page is the first rows of the whole,
--| and what comes after its last row is the rest of the whole
--| ([`Sql.Ordered.afterRest`]), which the later pages read.
theorem Sql.Ordered.pagesAreAll ∀ [auto eq: DecEq row] (ordered: Sql.Ordered db row out)
    (resumes: Sql.Ordered.Resumes db row out ordered)
    (state: db) (size most: Nat)
    (unlimited: ordered.count = None)
    (some: 0 < size)
    (apart: List.Distinct ((ordered.rows state).map ordered.rank))
    (enough: (ordered.rows state).length ≤ most):
    (ordered.pages state size most).concat = ordered.run state :=
  let whole := ordered.whole state
  let allowed := ordered.wholeAllowed state
  let long: whole.length = (ordered.rows state).length := List.permLength _ _ allowed.left
  let all: ordered.run state = whole.map ordered.shown := rewrite unlimited
  match most with
    | Zero =>
      let none: whole = [] := List.lengthZero _ (rewrite long then arithmetic)
      rewrite all, none
    | Succ most =>
      match ends: (whole.take size).last with
        | None =>
          let none: whole = [] := List.takeNoLast whole size some ends
          rewrite all, none
        | Some last =>
          let rest := whole.drop size
          let Witness front page := List.endsInLast (whole.take size) last ends
          let split: whole = front ++ [last, ..rest] := calc whole
            _ = whole.take size ++ rest := (List.appendTakeDrop whole size).flipped
            _ = (front ++ [last]) ++ rest := rewrite page
            _ = front ++ [last, ..rest] := List.appendAssoc front [last] rest
          let here: ordered.AllowsWhole state (front ++ [last, ..rest]) := rewrite <- split then allowed
          let Witness steps (Both after restAllowed) := ordered.afterRest resumes state front last rest apart here
          let next := ordered.beyond steps
          let nextResumes: Sql.Ordered.Resumes db row out next := { some = resumes.some, back = resumes.back }
          let ranks: List.Distinct (front.map ordered.rank ++ [last, ..rest].map ordered.rank) :=
            rewrite <- List.mapAppend front [last, ..rest] ordered.rank then
              List.distinctMapPerm _ ordered.rank _ here.left apart
          let nextApart: List.Distinct ((next.rows state).map next.rank) :=
            List.distinctMapPerm _ ordered.rank rest
              (List.permSym _ _ restAllowed.left)
              (List.distinctAppendRight _ _ ranks).right
          let shorter: (next.rows state).length ≤ most :=
            let total: whole.length = front.length + (rest.length + 1) :=
              Eq.trans (Eq.cong .length split) (List.lengthAppend front [last, ..rest])
            arithmetic [List.permLength _ _ restAllowed.left]
          let later := next.pagesAreAll nextResumes state size most unlimited some nextApart shorter
          let nextIs: next.run state = rest.map ordered.shown :=
            rewrite next.wholeIs state rest nextApart restAllowed, unlimited
          rewrite after, later, nextIs, all then
            (rewrite <- List.mapAppend (whole.take size) rest ordered.shown, List.appendTakeDrop whole size)

-- That an order can be gone on from, found by computing for one written with
-- the library's orders: [`Sql.Table.pagesAreAll`] looks for it.

instance Sql.Order.decResumesAscending [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] [of: FieldOf row a]:
    Decidable (Sql.Order.Resumes row (Sql.ascending of)) :=
  { holds = True, sound = yes => (Sql.the of).ascendingResumes, complete = given => byComputing }

instance Sql.Order.decResumesDescending [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] [of: FieldOf row a]:
    Decidable (Sql.Order.Resumes row (Sql.descending of)) :=
  { holds = True, sound = yes => (Sql.the of).descendingResumes, complete = given => byComputing }

instance Sql.Order.decResumesTextAscending [by: Sql.ByCodePoint row a]:
    Decidable (Sql.Order.Resumes row by.ascending) :=
  { holds = True, sound = yes => by.ascendingResumes, complete = given => byComputing }

instance Sql.Order.decResumesTextDescending [by: Sql.ByCodePoint row a]:
    Decidable (Sql.Order.Resumes row by.descending) :=
  { holds = True, sound = yes => by.descendingResumes, complete = given => byComputing }

--| A query's rows in one order can be gone on from where the order can.
instance Sql.Ordered.decResumesOrdered [query: Sql.Query db row] [order: Sql.Order row]
    [auto resumes: Sql.Order.Resumes row order]:
    Decidable (Sql.Ordered.Resumes db row row (query.ordered order)) :=
  { holds = True, sound = yes => query.asFrom.orderedResumes order resumes, complete = given => byComputing }

--| And in one more.
instance Sql.Ordered.decResumesThenBy [ordered: Sql.Ordered db row out] [order: Sql.Order row]
    [auto before: Sql.Ordered.Resumes db row out ordered]
    [auto resumes: Sql.Order.Resumes row order]:
    Decidable (Sql.Ordered.Resumes db row out (ordered.thenBy order)) :=
  { holds = True, sound = yes => ordered.thenByResumes order before resumes, complete = given => byComputing }

--| Only some values of each.
instance Sql.Ordered.decResumesSelect [ordered: Sql.Ordered db row any] [choice: Sql.Choice row out]
    [auto before: Sql.Ordered.Resumes db row any ordered]:
    Decidable (Sql.Ordered.Resumes db row out (ordered.select choice)) :=
  { holds = True, sound = yes => { some = before.some, back = before.back }, complete = given => byComputing }
