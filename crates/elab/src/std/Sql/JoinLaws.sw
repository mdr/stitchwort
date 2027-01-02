-- What an author may lean on about joins, `exists`, order and totals, by
-- name. Each is about the model; that a database agrees with the model
-- is tested against a real one, not proved
-- (docs/proposals/sql-library.md, "Step 2").

--| A column of a join's left side is written with that side, whatever it is
--| called, `left.due` itself included.
theorem Sql.sidedLeft ∀ (name: Text): Sql.sided (Text.append "left." name) = "\"l\"." ++ Sql.name name :=
  rewrite Text.stripPrefixAppend "left." name

--| A column of a join's right side is written with that side.
theorem Sql.sidedRight ∀ (name: Text): Sql.sided (Text.append "right." name) = "\"r\"." ++ Sql.name name :=
  rewrite Text.stripPrefixAppend "right." name

--| A field of a field is called by both names joined with a dot. A field
--| that a program writes has a step, so `named` holds of it.
theorem Sql.columnThen ∀ [a b row: Type] (outer: FieldOf row a) (inner: FieldOf a b) (step: FieldOf.Step)
    (one: outer.steps = [step])
    (named: inner.steps ≠ []):
    (Sql.column (outer.then inner)).name = Text.append step.name (Text.append "." (Sql.column inner).name) :=
  let more: inner.steps.map .name ≠ [] := match inner.steps, named with
    | [], some => (some byComputing).impossible
    | [first, ..rest], _ => List.consNotNil first.name (rest.map .name)
  rewrite one then Text.joinWithConsNonEmpty step.name (inner.steps.map .name) "." more

--| A field of a join's left row is sent as [`Sql.ofLeft`] sends that
--| column: `(.left.due)` as `"l"."due"`, whatever columns the two tables
--| have.
theorem Sql.theLeft ∀ [a row other: Type] (of: FieldOf row a)
    (named: of.steps ≠ []):
    (Sql.the ((.left: FieldOf (Sql.Joined row other) row).then of)).said Sql.sided
      = (Sql.ofLeft [other := other] of).said Sql.sided :=
  Eq.trans
    (Eq.cong Sql.sided (Sql.columnThen (.left: FieldOf (Sql.Joined row other) row) of _ byComputing named))
    (Sql.sidedLeft (Sql.column of).name)

--| A field of a join's right row is sent as [`Sql.ofRight`] sends that
--| column.
theorem Sql.theRight ∀ [a row other: Type] (of: FieldOf row a)
    (named: of.steps ≠ []):
    (Sql.the ((.right: FieldOf (Sql.Joined other row) row).then of)).said Sql.sided
      = (Sql.ofRight [other := other] of).said Sql.sided :=
  Eq.trans
    (Eq.cong Sql.sided (Sql.columnThen (.right: FieldOf (Sql.Joined other row) row) of _ byComputing named))
    (Sql.sidedRight (Sql.column of).name)

--| Every row of a join is a row of each side, and the two go together.
theorem Sql.Query.joinSound ∀ (left: Sql.Query db a) (right: Sql.Query db b) (on: Sql.On a b)
    (state: db) (pair: Sql.Joined a b)
    (found: pair ∈ (left.join right on).rows state):
    (pair.left ∈ left.rows state) ∧ (pair.right ∈ right.rows state) ∧ (on.matches pair.left pair.right = True) :=
  match List.memFlatMap.forward found with
    | (l, inLeft, inMatches) =>
      match List.memMapElim
        (r => { left = l, right = r })
        pair
        ((right.rows state).filter (on.matches l))
        inMatches with
        | Witness r (Both kept same) =>
          let both := List.memFilterElim (right.rows state) (on.matches l) kept
          rewrite <- same then Both inLeft (Both both.left both.right)

--| Two rows that go together, one of each side, are a row of the join.
theorem Sql.Query.joinFinds ∀ (left: Sql.Query db a) (right: Sql.Query db b) (on: Sql.On a b) (state: db) (l: a) (r: b)
    (inLeft: l ∈ left.rows state)
    (inRight: r ∈ right.rows state)
    (together: on.matches l r = True):
    { left = l, right = r } ∈ (left.join right on).rows state :=
  List.memFlatMapIntro
    (l => ((right.rows state).filter (on.matches l)).map (r => { left = l, right = r }))
    l
    { left = l, right = r }
    (left.rows state)
    inLeft
    (List.memMapIntro
      ((right.rows state).filter (on.matches l))
      r
      (List.memFilterIntro (right.rows state) (on.matches l) inRight together)
      (r => { left = l, right = r }))

--| A left row is among what is found for it: with its first right row,
--| or with `None`.
theorem Sql.On.foundKeeps ∀ (on: Sql.On a b) (rights: List b) (l: a): ∃ (pair ∈ on.found rights l) => pair.left = l :=
  match matching: rights.filter (on.matches l) with
    | [] => ({ left = l, right = None }, Inl byComputing, byComputing)
    | [first, ..rest] => ({ left = l, right = Some first }, Inl byComputing, byComputing)

--| A left join loses no left row: each is in the answer, with a right
--| row or with `None`.
theorem Sql.Query.leftJoinKeeps ∀ (left: Sql.Query db a) (right: Sql.Query db b) (on: Sql.On a b) (state: db) (l: a)
    (inLeft: l ∈ left.rows state):
    ∃ (pair ∈ (left.leftJoin right on).rows state) => pair.left = l :=
  match on.foundKeeps (right.rows state) l with
    | (pair, member, same) =>
      (pair, List.memFlatMapIntro (on.found (right.rows state)) l pair (left.rows state) inLeft member, same)

--| `whereAny` agrees with a join that isn't empty: a row is kept exactly
--| when the join has a row with it on the left.
theorem Sql.Query.whereAnyMeans ∀ (query: Sql.Query db a) (others: Sql.Query db b) (on: Sql.On a b) (state: db) (l: a):
    (l ∈ (query.whereAny others on).rows state) ↔ (∃ (pair ∈ (query.join others on).rows state) => pair.left = l) :=
  {
    forward = kept =>
      let both := List.memFilterElim (query.rows state) (r => (others.rows state).any (on.matches r)) kept
      match (List.anyReads (others.rows state) (on.matches l)).forward both.right with
        | (r, inOthers, together) =>
          ({ left = l, right = r }, query.joinFinds others on state l r both.left inOthers together, byComputing),
    backward = match
      | (pair, member, same) =>
        let sound := query.joinSound others on state pair member
        rewrite <- same then
          List.memFilterIntro
            (query.rows state)
            (r => (others.rows state).any (on.matches r))
            sound.left
            (List.anyOfMem (others.rows state) (on.matches pair.left) pair.right sound.right.right sound.right.left)
  }

--| Every row `whereNone` keeps is a row of the query that goes with no
--| row of the others.
theorem Sql.Query.whereNoneSound ∀ (query: Sql.Query db a) (others: Sql.Query db b) (on: Sql.On a b) (state: db) (l: a)
    (kept: l ∈ (query.whereNone others on).rows state):
    (l ∈ query.rows state) ∧ (∀ (r ∈ others.rows state) => on.matches l r = False) :=
  let both := List.memFilterElim (query.rows state) (r => !((others.rows state).any (on.matches r))) kept
  let none: (others.rows state).any (on.matches l) = False := Bool.notTrue _ both.right
  Both both.left ((List.anyReadsFalse (others.rows state) (on.matches l)).forward none)

--| [`Sql.Query.noneFound`] for a query whose `any` answered no: no row of
--| the table passes all the tests. `passes` is a proof for each `.where`, in
--| order, and `()`:
--|
--|     (openFor bike).notAny none member (Sql.isFinds .bike job same, Sql.isFinds .done job open, ())
theorem Sql.Query.notAny ∀ [rows: List row] [state: db] [r: row] (query: Sql.Query db row)
    (none: query.any.value state = False)
    (member: r ∈ rows)
    [auto narrows: Sql.Narrows row (query.rows state) (Sql.passing rows (query.tests state))]
    (passes: Sql.PassesAll (query.tests state) r):
    Void :=
  match found: query.rows state with | [] => query.noneFound found member [narrows := narrows] passes

--| The model's whole order is one a database may give.
theorem Sql.Ordered.wholeAllowed ∀ (ordered: Sql.Ordered db row out) (state: db):
    ordered.AllowsWhole state (ordered.whole state) :=
  Both
    (List.sortOnPerm (ordered.rows state) ordered.rank)
    (List.sortBySorted
      (first second => Ord.compare (ordered.rank first) (ordered.rank second))
      (first second => Ord.leTotal (ordered.rank first) (ordered.rank second))
      (ordered.rows state))

--| What `run` gives is an answer a database may give.
theorem Sql.Ordered.runAllowed ∀ (ordered: Sql.Ordered db row out) (state: db):
    ordered.Allows state (ordered.run state) :=
  Witness (ordered.whole state) (Both (ordered.wholeAllowed state) byComputing)

--| What a limit leaves is read from rows of the whole.
theorem Sql.Ordered.cutFrom ∀ (ordered: Sql.Ordered db row out) (whole: List row) (shown: out)
    (given: shown ∈ ordered.cut whole):
    ∃ (r ∈ whole) => ordered.shown r = shown :=
  match limit: ordered.count with
    | None =>
      match List.memMapElim ordered.shown shown whole given with
        | Witness r (Both inWhole same) => (r, inWhole, same)
    | Some count =>
      match List.memMapElim ordered.shown shown (whole.take count) given with
        | Witness r (Both inTaken same) => (r, List.memTake whole r count inTaken, same)

--| Everything in any answer a database may give to a ordered query, with
--| or without a limit, is read from one of its rows on the model.
theorem Sql.Ordered.allowedFrom ∀ [auto eq: DecEq row] (ordered: Sql.Ordered db row out) (state: db) (answer: List out)
    (allowed: ordered.Allows state answer) (shown: out)
    (given: shown ∈ answer):
    ∃ (r ∈ ordered.rows state) => ordered.shown r = shown :=
  match allowed with
    | Witness whole (Both isWhole cut) =>
      match ordered.cutFrom whole shown (rewrite <- cut then given) with
        | (r, inWhole, same) => (r, List.memPermElim whole (ordered.rows state) isWhole.left r inWhole, same)

--| Adding a row to the groups adds one row to them.
theorem Sql.Members.addLength ∀ [auto eq: DecEq k] (get: row → k) (new: row) (groups: List (Sql.Members k row)):
    (Sql.Members.add get new groups).sumBy (group => group.members.length)
      = groups.sumBy (group => group.members.length) + 1 :=
  match groups with
    | [] => byComputing
    | [first, ..rest] =>
      match same: get new == first.key with
        | True =>
          rewrite List.sumByCons rest { key = first.key, members = [new, ..first.members] } (.members.length),
              List.sumByCons rest first (.members.length) then
            arithmetic
        | False =>
          rewrite List.sumByCons (Sql.Members.add get new rest) first (.members.length),
              List.sumByCons rest first (.members.length),
              Sql.Members.addLength get new rest then
            arithmetic

--| Grouping loses and repeats no row: the groups' rows are as many as
--| the rows grouped.
theorem Sql.Members.keepAll ∀ [auto eq: DecEq k] (get: row → k) (rows: List row):
    (Sql.Members.of get rows).sumBy (group => group.members.length) = rows.length :=
  match rows with
    | [] => byComputing
    | [first, ..rest] => rewrite Sql.Members.addLength get first (Sql.Members.of get rest), Sql.Members.keepAll get rest

--| The counts of the groups add up to the count of all the rows.
theorem Sql.From.countsAddUp ∀ [auto eq: DecEq k] [auto stored: Sql.Stored k] (from: Sql.From db row)
    (key: Sql.Expr row k) (state: db):
    List.sum (((from.groupBy key Sql.count).rows state).map (group => group.total)) = (from.rows state).length :=
  let groups := Sql.Members.of key.column.get (from.rows state)
  calc List.sum (((from.groupBy key Sql.count).rows state).map (.total))
    _ = ((from.groupBy key Sql.count).rows state).sumBy (.total) := List.sumMap _ (.total)
    _ = groups.sumBy (.members.length) :=
      List.sumByMap groups (.total) (group => { key = group.key, total = group.members.length })
    _ = (from.rows state).length := Sql.Members.keepAll key.column.get (from.rows state)

--| A group's total is the total of its rows: some group of the rows put
--| together by key has this key and these rows.
theorem Sql.From.groupMeans ∀ [auto eq: DecEq k] [auto stored: Sql.Stored k] (from: Sql.From db row)
    (key: Sql.Expr row k) (total: Sql.Total row t) (state: db) (group: Sql.Group k t)
    (found: group ∈ (from.groupBy key total).rows state):
    ∃ (members ∈ Sql.Members.of key.column.get (from.rows state)) => group
      = { key = members.key, total = total.of members.members } :=
  match List.memMapElim
    (members => { key = members.key, total = total.of members.members })
    group
    (Sql.Members.of key.column.get (from.rows state))
    found with
    | Witness members (Both member same) => (members, member, same.flipped)

--| With several keys too, the counts of the groups add up to the count of
--| all the rows.
theorem Sql.From.allCountsAddUp ∀ [auto eq: DecEq (a, k)] [auto stored: Sql.Stored a] [auto rest: Sql.GroupKey g row k]
    (from: Sql.From db row) (keys: (Sql.Expr row a, g)) (state: db):
    List.sum (((from.groupByAll keys Sql.count).rows state).map (group => group.total)) = (from.rows state).length :=
  let of := ((rest.keys keys.snd).after keys.fst).shape.again
  let groups := Sql.Members.of of (from.rows state)
  calc List.sum (((from.groupByAll keys Sql.count).rows state).map (.total))
    _ = ((from.groupByAll keys Sql.count).rows state).sumBy (.total) := List.sumMap _ (.total)
    _ = groups.sumBy (.members.length) :=
      List.sumByMap groups (.total) (group => { key = group.key, total = group.members.length })
    _ = (from.rows state).length := Sql.Members.keepAll of (from.rows state)

--| With several keys a group's total is the total of its rows: some group
--| of the rows put together by all the keys has this key and these rows.
--| Every one of them has the group's value of each key
--| ([`Sql.Members.haveKey`]).
theorem Sql.From.allGroupMeans ∀ [auto eq: DecEq (a, k)] [auto stored: Sql.Stored a] [auto rest: Sql.GroupKey g row k]
    (from: Sql.From db row) (first: Sql.Expr row a) (others: g) (total: Sql.Total row t)
    (state: db) (group: Sql.Group (a, k) t)
    (found: group ∈ (from.groupByAll (first, others) total).rows state):
    ∃ (members ∈ Sql.Members.of (r => (first.column.get r, (rest.keys others).shape.again r)) (from.rows state)) =>
      group = { key = members.key, total = total.of members.members } :=
  match List.memMapElim
    (members => { key = members.key, total = total.of members.members })
    group
    (Sql.Members.of (r => (first.column.get r, (rest.keys others).shape.again r)) (from.rows state))
    found with
    | Witness members (Both member same) => (members, member, same.flipped)

--| The groups split the rows: the first group has some, and has all the
--| rows with its key, and the other groups split the rest.
def Sql.Members.Splits [auto eq: DecEq k] (get: row → k): (groups: List (Sql.Members k row)) → (rows: List row) → Prop
  | [], rows => rows = []
  | [first, ..rest], rows =>
    first.members.isEmpty = False
      ∧ first.members = rows.filter (r => get r == first.key)
      ∧ Sql.Members.Splits get rest (rows.filter (r => !(get r == first.key)))

theorem Sql.Members.addSplits ∀ [auto eq: DecEq k] (get: row → k) (new: row)
    (groups: List (Sql.Members k row)) (rows: List row)
    (before: Sql.Members.Splits get groups rows):
    Sql.Members.Splits get (Sql.Members.add get new groups) [new, ..rows] :=
  match groups with
    | [] =>
      let none: rows = [] := before
      let own: (get new == get new) = True := DecEq.refl (get new)
      rewrite none then (byComputing, (rewrite own), (rewrite own))
    | [first, ..rest] =>
      let (some, all, later) := before
      match same: get new == first.key with
        | True => (byComputing, (rewrite same, <- all), (rewrite same then later))
        | False => (
          some,
          (rewrite same then all),
          (rewrite same then Sql.Members.addSplits get new rest (rows.filter (r => !(get r == first.key))) later)
        )

theorem Sql.Members.ofSplits ∀ [auto eq: DecEq k] (get: row → k) (rows: List row):
    Sql.Members.Splits get (Sql.Members.of get rows) rows :=
  match rows with
    | [] => byComputing
    | [first, ..rest] => Sql.Members.addSplits get first (Sql.Members.of get rest) rest (Sql.Members.ofSplits get rest)

--| Of groups that split the rows, each has some, and all with its key.
--| By induction: a later group's rows are those with its key among the
--| rows the first left. Its key isn't the first's, or it would have none.
theorem Sql.Members.splitsAll ∀ [auto eq: DecEq k] (get: row → k) (groups: List (Sql.Members k row)) (rows: List row)
    (splits: Sql.Members.Splits get groups rows) (group: Sql.Members k row)
    (found: group ∈ groups):
    group.members.isEmpty = False ∧ group.members = rows.filter (r => get r == group.key) :=
  match groups with
    | [first, ..rest] =>
      let (some, all, later) := splits
      match found with
        | Inl isFirst => rewrite <- isFirst then (some, all)
        | Inr inRest =>
          let left := rows.filter (r => !(get r == first.key))
          let (someHere, here) := Sql.Members.splitsAll get rest left later group inRest
          match same: group.key == first.key with
            | True =>
              let key: group.key = first.key := DecEq.sound same
              let none: left.filter (r => get r == group.key) = [] := List.filterNone _ _ (r inLeft =>
                rewrite key then Bool.notTrue _ (List.memFilterElim rows (r => !(get r == first.key)) inLeft).right)
              let empty: group.members.isEmpty = True := rewrite here, none
              (Bool.trueNotFalse (Eq.trans empty.flipped someHere)).impossible
            | False =>
              (someHere, Eq.trans here (List.filterFilterWithin _ _ rows (r isIt => (rewrite DecEq.sound isIt, same))))

--| A group has every row with its key, in the rows' order, and no other.
theorem Sql.Members.areAll ∀ [auto eq: DecEq k] (get: row → k) (rows: List row) (group: Sql.Members k row)
    (found: group ∈ Sql.Members.of get rows):
    group.members = rows.filter (r => get r == group.key) :=
  (Sql.Members.splitsAll get (Sql.Members.of get rows) rows (Sql.Members.ofSplits get rows) group found).right

--| A group's total is that of all the rows with its key.
theorem Sql.From.groupIsAll ∀ [auto eq: DecEq k] [auto stored: Sql.Stored k] (from: Sql.From db row)
    (key: Sql.Expr row k) (total: Sql.Total row t) (state: db) (group: Sql.Group k t)
    (found: group ∈ (from.groupBy key total).rows state):
    group.total = total.of ((from.rows state).filter (r => key.column.get r == group.key)) :=
  match from.groupMeans key total state group found with
    | (members, member, same) => rewrite same, Sql.Members.areAll key.column.get (from.rows state) members member

--| Bookings per room per day, as an author says it: a group's total is that
--| of all the rows with its two keys, the first and the second.
theorem Sql.From.bothGroupIsAll ∀ [auto eq: DecEq (a, b)] [auto storedA: Sql.Stored a] [auto storedB: Sql.Stored b]
    (from: Sql.From db row) (first: Sql.Expr row a) (second: Sql.Expr row b) (total: Sql.Total row t)
    (state: db) (group: Sql.Group (a, b) t)
    (found: group ∈ (from.groupByAll (first, second) total).rows state):
    group.total = total.of ((from.rows state).filter (r => (first.column.get r, second.column.get r) == group.key)) :=
  match from.allGroupMeans first second total state group found with
    | (members, member, same) =>
      rewrite same, Sql.Members.areAll (r => (first.column.get r, second.column.get r)) (from.rows state) members member

--| What `least` answers is the value of some row, and at most the value
--| of every row that has one: of moments, the earliest.
theorem Sql.Expr.leastSound ∀ [auto extremal: Sql.Extremal a b] [auto ordered: Ord b] [auto plain: Sql.Plain b]
    (expr: Sql.Expr row a) (rows: List row) (least: b)
    (found: expr.least.of rows = Some least):
    (∃ (r ∈ rows) => extremal.present (expr.column.get r) = Some least)
      ∧ (∀ (r ∈ rows) (x: b) => extremal.present (expr.column.get r) = Some x → least <= x) :=
  let (member, below) := List.minimumSome (expr.presents rows) least found
  Both ((List.memFilterMap _ _ _).forward member) (r inRows x has =>
    below x ((List.memFilterMap _ _ _).backward (r, inRows, has)))

--| What `greatest` answers is the value of some row, and at least the
--| value of every row that has one: of moments, the latest.
theorem Sql.Expr.greatestSound ∀ [auto extremal: Sql.Extremal a b] [auto ordered: Ord b] [auto plain: Sql.Plain b]
    (expr: Sql.Expr row a) (rows: List row) (greatest: b)
    (found: expr.greatest.of rows = Some greatest):
    (∃ (r ∈ rows) => extremal.present (expr.column.get r) = Some greatest)
      ∧ (∀ (r ∈ rows) (x: b) => extremal.present (expr.column.get r) = Some x → x <= greatest) :=
  let (member, above) := List.maximumSome (expr.presents rows) greatest found
  Both ((List.memFilterMap _ _ _).forward member) (r inRows x has =>
    above x ((List.memFilterMap _ _ _).backward (r, inRows, has)))

--| A row passes `(Sql.dayOf field).passes (Sql.is day)` exactly when the
--| moment's date is the day.
theorem Sql.dayOfHolds ∀ (of: FieldOf row Instant) (day: Date) (r: row):
    ((Sql.dayOf of).passes (Sql.is day)).holds r = ((of.get r).date == day) :=
  cases

--| A row passes `expr.passes (Sql.is day)`, `expr` being a day worked out
--| from the row, exactly when that day is the one asked for.
theorem Sql.Expr.isDayHolds ∀ (expr: Sql.Expr row Date) (day: Date) (r: row):
    (expr.passes (Sql.is day)).holds r = (expr.column.get r == day) :=
  cases

--| A row passes `(Sql.monthOf field).passes (Sql.is first)` exactly when the
--| month of its day has `first` as its first day.
theorem Sql.monthOfHolds ∀ (of: FieldOf row Date) (first: Date) (r: row):
    ((Sql.monthOf of).passes (Sql.is first)).holds r = ((of.get r).firstOfMonth == first) :=
  (Sql.monthOf of).isDayHolds first r

--| A row passes `(Sql.atLeast moment).on field` exactly when the column's
--| moment is that one or later.
theorem Sql.atLeastHoldsInstant ∀ (of: FieldOf row Instant) (moment: Instant) (r: row):
    ((Sql.atLeast moment).on of).holds r = (moment.sinceEpoch ≤ (of.get r).sinceEpoch) :=
  cases

--| A row passes the opposite exactly when the column's moment is earlier.
theorem Sql.notAtLeastHoldsInstant ∀ (of: FieldOf row Instant) (moment: Instant) (r: row):
    ((Sql.atLeast moment).on of).not.holds r = ((of.get r).sinceEpoch < moment.sinceEpoch) :=
  cases

--| The rows of a day are those from its first moment up to the first of
--| the next day: asked for that way, an index on the column serves.
theorem Sql.dayOfIsRange ∀ (of: FieldOf row Instant) (day: Date) (r: row):
    ((Sql.dayOf of).passes (Sql.is day)).holds r
      = (((Sql.atLeast (Instant.at day 0 0 0)).on of).and
            ((Sql.atLeast (Instant.at (day.addDays 1) 0 0 0)).on of).not).holds r :=
  rewrite Sql.dayOfHolds of day r,
      Sql.Condition.andHolds,
      Sql.atLeastHoldsInstant of (Instant.at day 0 0 0) r,
      Sql.notAtLeastHoldsInstant of (Instant.at (day.addDays 1) 0 0 0) r then
    Instant.dateIsRange (of.get r) day

--| Among rows whose key is kept, exactly one has a value that some row
--| has and that is not null.
--| By induction: once the head has the value, a later row with it would
--| clash with the head, so the rest has none; until then the rest is
--| asked.
theorem Sql.Unique.oneWith ∀ (field: Sql.Field row) (value: Sql.Value) (rows: List row)
    (notNull: value.isNull = False)
    (kept: Sql.Unique.kept { fields = [field] } rows = True)
    (some: rows.any (r => field.write r == value) = True):
    (rows.filter (r => field.write r == value)).length = 1 :=
  match rows with
    | [head, ..rest] =>
      match noClash: rest.any (Sql.Unique.clash { fields = [field] } head), keptRest: Sql.Unique.kept
        { fields = [field] }
        rest with
        | False, True =>
          match isIt: field.write head == value with
            | True =>
              let headIs: field.write head = value := DecEq.sound isIt
              let none: rest.filter (r => field.write r == value) = [] :=
                List.filterNone (r => field.write r == value) rest (r inRest =>
                  match also: field.write r == value with
                    | False => byComputing
                    | True =>
                      let rIs: field.write r = value := DecEq.sound also
                      let apart :=
                        (List.anyReadsFalse rest (Sql.Unique.clash { fields = [field] } head)).forward noClash r inRest
                      let clash :=
                        Sql.Unique.clashOfSame
                          { fields = [field] }
                          head
                          r
                          (rewrite headIs, notNull)
                          (rewrite headIs, rIs)
                      (Bool.falseNotTrue (Eq.trans apart.flipped clash)).impossible)
              rewrite none
            | False => Sql.Unique.oneWith field value rest notNull keptRest some

--| With a sound reference, a join along it finds exactly one right row:
--| when the target's key is kept, a row whose reference is not null and
--| is present goes with exactly one row of the target. So joining along
--| `link.toTarget` neither loses such a row nor repeats it.
theorem Sql.Link.findsOne ∀ (link: Sql.Link db from to) (state: db) (r: from)
    (kept: Sql.Unique.kept { fields = [link.key] } (link.targetRows state) = True)
    (points: (link.column.write r).isNull = False)
    (present: link.present state r = True):
    ((link.targetRows state).filter (link.toTarget.matches r)).length = 1 :=
  let some: (link.targetRows state).any (target => link.key.write target == link.column.write r) = True :=
    Eq.trans (rewrite points) present
  let same :=
    List.filterCong
      (link.targetRows state)
      (link.toTarget.matches r)
      (target => link.key.write target == link.column.write r)
      (target => rewrite points)
  rewrite same then Sql.Unique.oneWith link.key (link.column.write r) (link.targetRows state) points kept some

--| While a link is intact, a row whose reference is not null goes with a
--| row of the target. A saved write leaves it intact
--| ([`Sql.Table.deleteIntact`]), and what the two rows then share is
--| [`Sql.matchesSound`].
theorem Sql.Link.intactFinds ∀ (link: Sql.Link db from to) (state: db)
    (intact: link.back.intact state = True) (r: from)
    (member: r ∈ link.rows state)
    (points: (link.column.write r).isNull = False):
    ∃ (target ∈ link.targetRows state) => link.toTarget.matches r target = True :=
  let present: link.present state r = True := List.allMember (link.present state) (link.rows state) intact r member
  let some: (link.targetRows state).any (target => link.key.write target == link.column.write r) = True :=
    Eq.trans (rewrite points) present
  let (target, there, same) := List.anyMember _ _ (List.anyToAny _ _ some)
  (target, there, rewrite points then same)

--| What is found for a left row: the row itself with a right row that
--| goes with it, or with `None` only when no right row does.
--| By cases on the right rows that go with it: none, so the one answer
--| is `None` and any right row that went with it would be among them; or
--| some, and each answer is one of them.
theorem Sql.On.foundSound ∀ (on: Sql.On a b) (rights: List b) (l: a) (pair: Sql.Joined a (Option b))
    (member: pair ∈ on.found rights l):
    pair.left = l ∧ on.Says rights l pair.right :=
  match matching: rights.filter (on.matches l), member with
    | [], Inl same =>
      let none: rights.any (on.matches l) = False := (List.anyReadsFalse rights (on.matches l)).backward (r inRights =>
        match goes: on.matches l r with
          | False => byComputing
          | True =>
            let kept: r ∈ rights.filter (on.matches l) := List.memFilterIntro rights (on.matches l) inRights goes
            let inNone: r ∈ ([]: List b) := kept
            inNone.impossible)
      rewrite <- same then Both byComputing none
    | [first, ..rest], inFound =>
      match List.memMapElim (r => { left = l, right = Some r }) pair [first, ..rest] inFound with
        | Witness r (Both inMatching same) =>
          let kept: r ∈ rights.filter (on.matches l) := rewrite matching then inMatching
          let both := List.memFilterElim rights (on.matches l) kept
          rewrite <- same then Both byComputing (Both both.left both.right)

--| Every row of a left join is a row of the left side, with a right row
--| that goes with it, or with `None` only when no right row does.
theorem Sql.Query.leftJoinSound ∀ (left: Sql.Query db a) (right: Sql.Query db b) (on: Sql.On a b)
    (state: db) (pair: Sql.Joined a (Option b))
    (found: pair ∈ (left.leftJoin right on).rows state):
    (pair.left ∈ left.rows state) ∧ on.Says (right.rows state) pair.left pair.right :=
  match List.memFlatMap.forward found with
    | (l, inLeft, inFound) =>
      let sound := on.foundSound (right.rows state) l pair inFound
      rewrite sound.left then Both inLeft sound.right

--| Adding a row keeps each group's rows to those with its key.
--| By induction on the groups: the new row joins the first group whose
--| key it has, or is a group by itself, and no other group changes.
theorem Sql.Members.addHaveKey ∀ [auto eq: DecEq k] (get: row → k) (new: row) (groups: List (Sql.Members k row))
    (before: ∀ (group ∈ groups) (member ∈ group.members) => get member = group.key):
    ∀ (group ∈ Sql.Members.add get new groups) (member ∈ group.members) => get member = group.key :=
  match groups with
    | [] => group isOnly member inIt =>
      match isOnly with
        | Inl same =>
          let inNew: member ∈ [new] := rewrite <- same at inIt then inIt
          match inNew with
            | Inl isNew => rewrite <- same, <- isNew
            | Inr none => none.impossible
        | Inr none => none.impossible
    | [first, ..rest] =>
      match same: get new == first.key with
        | True => group inGroups member inIt =>
          match inGroups with
            | Inl isFirst =>
              let inBoth: member ∈ [new, ..first.members] := rewrite <- isFirst at inIt then inIt
              match inBoth with
                | Inl isNew => rewrite <- isFirst, <- isNew then DecEq.sound same
                | Inr old => rewrite <- isFirst then before first (Inl byComputing) member old
            | Inr inRest => before group (Inr inRest) member inIt
        | False => group inGroups member inIt =>
          match inGroups with
            | Inl isFirst => before group (Inl isFirst) member inIt
            | Inr inAdded =>
              Sql.Members.addHaveKey get new rest
                (other inOthers => before other (Inr inOthers))
                group
                inAdded
                member
                inIt

--| Every row of a group has the group's key.
theorem Sql.Members.haveKey ∀ [auto eq: DecEq k] (get: row → k) (rows: List row):
    ∀ (group ∈ Sql.Members.of get rows) (member ∈ group.members) => get member = group.key :=
  match rows with
    | [] => group inNone => inNone.impossible
    | [first, ..rest] => Sql.Members.addHaveKey get first (Sql.Members.of get rest) (Sql.Members.haveKey get rest)

--| Every row of any answer to an ordered query that answers whole rows
--| (no `select` after the order) is one of its rows on the model. With
--| [`Sql.Query.whereSound`] that says what every row shown satisfies.
--| `plain` is `r => byComputing`.
theorem Sql.Ordered.allowedRows ∀ [auto eq: DecEq row] (ordered: Sql.Ordered db row row) (state: db) (answer: List row)
    (plain: ∀ (r: row) => ordered.shown r = r)
    (allowed: ordered.Allows state answer) (r: row)
    (given: r ∈ answer):
    r ∈ ordered.rows state :=
  match ordered.allowedFrom state answer allowed r given with
    | (source, inRows, same) => rewrite <- same, plain source then inRows

--| An answer without a limit is the whole rows in order, each as the
--| answer has it: each row may come before the next.
theorem Sql.Ordered.allowedSorted ∀ (ordered: Sql.Ordered db row out) (state: db) (answer: List out)
    (unlimited: ordered.count = None) (allowed: ordered.Allows state answer):
    ∃ (whole: List row) => List.Sorted ordered.inOrder whole ∧ answer = whole.map ordered.shown :=
  match allowed with
    | Witness whole (Both isWhole cut) => Witness whole (Both isWhole.right (rewrite unlimited at cut then cut))

--| With no limit, every answer a database may give an ordered read
--| holds every row, as the answer shows it. With [`Sql.Ordered.allowedFrom`]
--| the answer holds exactly the rows.
theorem Sql.Ordered.allowedAll ∀ [auto eq: DecEq row] (ordered: Sql.Ordered db row out) (state: db) (answer: List out)
    (unlimited: ordered.count = None)
    (allowed: ordered.Allows state answer) (r: row)
    (found: r ∈ ordered.rows state):
    ordered.shown r ∈ answer :=
  match allowed with
    | Witness whole (Both isWhole cut) =>
      let inWhole := List.memPermElim _ whole (List.permSym whole _ isWhole.left) r found
      let all: answer = whole.map ordered.shown := rewrite unlimited at cut then cut
      rewrite all then List.memMapIntro whole r inWhole ordered.shown

--| With no limit, every answer a database may give an ordered read is
--| all the rows in some allowed order, each as the answer shows it:
--| what `Sql.Ordered.Allows` says, opened.
theorem Sql.Ordered.allowedWhole ∀ (ordered: Sql.Ordered db row out) (state: db) (answer: List out)
    (unlimited: ordered.count = None) (allowed: ordered.Allows state answer):
    ∃ (whole: List row) => List.Perm whole (ordered.rows state)
      ∧ List.Sorted ordered.inOrder whole
      ∧ answer = whole.map ordered.shown :=
  match allowed with
    | Witness whole (Both isWhole cut) =>
      Witness whole (Both isWhole.left (Both isWhole.right (rewrite unlimited at cut then cut)))

--| Every row of an answer a database may give a select is one of its
--| rows.
theorem Sql.Rows.allowedFrom ∀ [auto eq: DecEq row] (rows: Sql.Rows db row) (state: db) (answer: List row)
    (allowed: rows.Allows state answer) (r: row)
    (given: r ∈ answer):
    r ∈ rows.rows state :=
  List.memPermElim answer (rows.rows state) allowed r given

--| Every answer a database may give a select holds every one of its
--| rows.
theorem Sql.Rows.allowedAll ∀ [auto eq: DecEq row] (rows: Sql.Rows db row) (state: db) (answer: List row)
    (allowed: rows.Allows state answer) (r: row)
    (found: r ∈ rows.rows state):
    r ∈ answer :=
  List.memPermElim (rows.rows state) answer (List.permSym answer (rows.rows state) allowed) r found

--| Every row of an answer a database may give a join is one of its rows.
theorem Sql.From.allowedFrom ∀ [auto eq: DecEq row] (from: Sql.From db row) (state: db) (answer: List row)
    (allowed: from.Allows state answer) (r: row)
    (given: r ∈ answer):
    r ∈ from.rows state :=
  List.memPermElim answer (from.rows state) allowed r given

--| Every answer a database may give a join holds every one of its rows.
theorem Sql.From.allowedAll ∀ [auto eq: DecEq row] (from: Sql.From db row) (state: db) (answer: List row)
    (allowed: from.Allows state answer) (r: row)
    (found: r ∈ from.rows state):
    r ∈ answer :=
  List.memPermElim (from.rows state) answer (List.permSym answer (from.rows state) allowed) r found

--| Two rows that go together on a pair of columns hold the same value
--| there: for a link, `Sql.matchesSound (.reader) (.id) loan reader
--| together`, where `together` is
--| `Library.borrower.toTarget.matches loan reader = True`.
theorem Sql.matchesSound ∀ [auto stored: Sql.Stored a] (from: FieldOf left a) (to: FieldOf right a) (l: left) (r: right)
    (together: Sql.On.matches { left = Sql.field from, right = Sql.field to } l r = True):
    to.get r = from.get l :=
  let same: stored.write (to.get r) = stored.write (from.get l) := DecEq.sound (Bool.andRight together)
  let read := stored.back (to.get r)
  Result.okInjective (Eq.trans (rewrite same at read then read).flipped (stored.back (from.get l)))

--| Two rows that hold the same value in a pair of columns go together,
--| when the value is not null (`present` is `byComputing` for a column
--| that is not an `Option`).
theorem Sql.matchesFinds ∀ [auto stored: Sql.Stored a] (from: FieldOf left a) (to: FieldOf right a) (l: left) (r: right)
    (present: (stored.write (from.get l)).isNull = False)
    (same: to.get r = from.get l):
    Sql.On.matches { left = Sql.field from, right = Sql.field to } l r = True :=
  rewrite same, present then DecEq.refl (stored.write (from.get l))

-- What is written is read back, for each reader beside a table's
-- (`Sql.Table.readWritten`). "Written" is the cells a database sends for
-- a value the library wrote: a field's `cell`, a total's `cell`.

--| A total's cells, whatever they are called, are read back as the total: of
--| a record of several, as the record.
theorem Sql.Total.readBack ∀ (total: Sql.Total row a) (table: Text) (naming called: Text → Text) (x: a):
    total.only table naming (total.cells called x) = Ok x :=
  let law := total.law table naming called x []
  rewrite List.appendNil (total.cells called x) at law then (rewrite law)

--| The one row of a total over all rows is read back: the cells for what
--| the model answers read as that answer.
theorem Sql.From.totalReadBack ∀ (from: Sql.From db row) (total: Sql.Total row a) (state: db) (called: Text → Text):
    (from.total total).read (total.cells called (total.of (from.rows state))) = Ok (total.of (from.rows state)) :=
  total.readBack from.name from.naming called (total.of (from.rows state))

--| A shape reads the cells written for a record, and nothing over, as
--| `again` of it.
theorem Sql.Shape.wholeWritten ∀ (shape: Sql.Shape row f) (table: Text) (r: row):
    shape.whole table (shape.fields.map (.cell r)) = Ok (shape.again r) :=
  let law := shape.law table r []
  rewrite List.appendNil (shape.fields.map (.cell r)) at law then (rewrite law)

--| Chosen columns are read back: the cells written for a row's chosen
--| values read as what the model answers for that row. One line whatever
--| the columns, nullable or not: the shape carries the law cell by cell.
theorem Sql.From.selectReadBack ∀ (from: Sql.From db row) (choice: Sql.Choice row out) (r: row):
    (from.select choice).read (choice.shape.fields.map (.cell r)) = Ok (choice.shape.again r) :=
  choice.shape.wholeWritten from.name r

--| A join's row is read back: where each side reads its own cells, the
--| join reads the left cells followed by the right as the pair.
theorem Sql.Query.joinReadBack ∀ (left: Sql.Query db a) (right: Sql.Query db b) (on: Sql.On a b) (l: a)
    (r: b) (leftCells rightCells: List Sql.Cell)
    (wide: leftCells.length = left.columns.length)
    (readLeft: left.read leftCells = Ok l)
    (readRight: right.read rightCells = Ok r):
    (left.join right on).read (leftCells ++ rightCells) = Ok { left = l, right = r } :=
  rewrite <- wide, List.takeAppend leftCells rightCells, List.dropAppend leftCells rightCells, readLeft, readRight

--| A left join's row with a right row is read back with it: the right
--| cells are not those of no row.
theorem Sql.Query.leftJoinReadBack ∀ (left: Sql.Query db a) (right: Sql.Query db b) (on: Sql.On a b) (l: a)
    (r: b) (leftCells rightCells: List Sql.Cell)
    (wide: leftCells.length = left.columns.length)
    (readLeft: left.read leftCells = Ok l)
    (there: on.absent rightCells = False)
    (readRight: right.read rightCells = Ok r):
    (left.leftJoin right on).read (leftCells ++ rightCells) = Ok { left = l, right = Some r } :=
  rewrite <- wide,
      List.takeAppend leftCells rightCells,
      readLeft,
      <- wide,
      List.dropAppend leftCells rightCells,
      there,
      readRight

--| A left join's row with no right row is read back with `None`.
theorem Sql.Query.leftJoinReadNone ∀ (left: Sql.Query db a) (right: Sql.Query db b) (on: Sql.On a b)
    (l: a) (leftCells rightCells: List Sql.Cell)
    (wide: leftCells.length = left.columns.length)
    (readLeft: left.read leftCells = Ok l)
    (none: on.absent rightCells = True):
    (left.leftJoin right on).read (leftCells ++ rightCells) = Ok { left = l, right = None } :=
  rewrite <- wide, List.takeAppend leftCells rightCells, readLeft, <- wide, List.dropAppend leftCells rightCells, none

--| A written value that is not null is sent as a text, not as a null.
theorem Sql.Value.sentOfPresent ∀ (value: Sql.Value) (present: value.isNull = False): value.sent.isNone = False :=
  match value with
    | Sql.Value.Words text => byComputing
    | Sql.Value.Whole number => byComputing
    | Sql.Value.Flag flag => byComputing
    | Sql.Value.Moment instant => byComputing
    | Sql.Value.Day date => byComputing

--| The cells written for a right row that was found are not those of no
--| row: the column the join is on has a value, since a null goes with
--| nothing. `named` says the cells called by that column's name are that
--| column's (`field isIt named => cases` for a table's own columns).
--| So "no right row" is never read where there was one.
theorem Sql.On.foundNotAbsent ∀ (on: Sql.On a b) (fields: List (Sql.Field b)) (l: a) (r: b)
    (goes: on.matches l r = True)
    (named: ∀ (field ∈ fields) => field.name = on.right.name → field.write r = on.right.write r):
    on.absent (fields.map (.cell r)) = False :=
  let present: (on.right.write r).isNull = False := match isNull: (on.left.write l).isNull with
    | False =>
      match same: on.right.write r == on.left.write l with
        | True => rewrite DecEq.sound same then isNull
  rewrite List.anyMap fields (cell => cell.name == on.right.name && cell.text.isNone) (.cell r) then
    (List.anyReadsFalse fields (field => (field.cell r).name == on.right.name && (field.cell r).text.isNone)).backward
      (field member =>
        match isIt: field.name == on.right.name with
          | False => byComputing
          | True =>
            rewrite named field member (DecEq.sound isIt) then Sql.Value.sentOfPresent (on.right.write r) present)

--| A group's row is read back: the key's cell, then the total's, or those of
--| each of several totals.
theorem Sql.From.groupReadBack ∀ [auto eq: DecEq k] [auto stored: Sql.Stored k] (from: Sql.From db row)
    (key: Sql.Expr row k) (total: Sql.Total row t) (r: row) (called: Text → Text) (x: t):
    (from.groupBy key total).read [key.inAnswer.field.cell r, ..total.cells called x]
      = Ok { key = key.column.get r, total = x } :=
  rewrite key.inAnswer.readWritten from.name r (total.cells called x), total.readBack from.name from.naming called x

--| A group's row is read back from groups in order too, where its key is
--| called `key` and a total of one value `total`.
theorem Sql.Groups.orderedReadBack ∀ [auto eq: DecEq k] [auto storedKey: Sql.Stored k] [auto stored: Sql.Stored t]
    (from: Sql.From db row) (key: Sql.Expr row k) (said: (naming: Text → Text) → Text) (of: List row → t)
    (order: Sql.Order (Sql.Group k t)) (r: row) (x: t):
    let total := Sql.Total.one said of
    ((from.groupBy key total).ordered order).read [
      { key.inAnswer.field.cell r | name = "key" },
      ..total.cells (_ => "total") x
    ]
      = Ok { key = key.column.get r, total = x } :=
  from.groupReadBack key (Sql.Total.one said of) r (_ => said from.naming) x

--| Groups in order are always selected from the groups as a query of their
--| own, whatever they are ordered by and whatever is chosen of them. So
--| a column's name in the order, or in the choice, is one that
--| [`Sql.Groups.nested`] gives, and never the grouped table's.
theorem Sql.Groups.orderedSource ∀ (groups: Sql.Groups db k t)
    (order: Sql.Order (Sql.Group k t)) (choice: Sql.Choice (Sql.Group k t) out):
    (groups.ordered order).tail = groups.nested ∧ ((groups.ordered order).select choice).tail = groups.nested :=
  rewrite List.appendNil groups.bounded then Both byComputing byComputing

--| With several keys a group's row is read back: each key's cell, then the
--| total's.
theorem Sql.From.allGroupReadBack ∀ [auto eq: DecEq (a, k)] [auto stored: Sql.Stored a]
    [auto rest: Sql.GroupKey g row k] (from: Sql.From db row) (first: Sql.Expr row a) (others: g)
    (total: Sql.Total row t) (r: row) (called: Text → Text) (x: t):
    (from.groupByAll (first, others) total).read
      ([first.inAnswer.field.cell r, ..(rest.keys others).shape.fields.map (.cell r)] ++ total.cells called x)
      = Ok { key = (first.column.get r, (rest.keys others).shape.again r), total = x } :=
  let law := ((rest.keys others).after first).shape.law from.name r (total.cells called x)
  rewrite law, total.readBack from.name from.naming called x
