import Sql.Way (Kept, Reversed)
import Sql.Answer (Cells)
import Sql.Value (Whole)

-- What an author may lean on about the `Sql` ability under its model, by
-- name, and the ability's own tests. A file of its own, so that programs
-- using `Sql` don't check these proofs. docs/proposals/sql-ability.md.

--| Whatever is picked, the rows are the same rows.
theorem Sql.Way.pickedPerm ∀ (picks: List Nat) (rows: List a): List.Perm (Sql.Way.picked picks rows) rows :=
  match picks with
    | [] => List.permRefl rows
    | [pick, ..later] =>
      match found: rows.get pick with
        | None => Sql.Way.pickedPerm later rows
        | Some row =>
          let rest := rows.removeAt pick
          let same: List.Perm [row, ..Sql.Way.picked later rest] [row, ..rest] := p =>
            rewrite List.occurrencesCons (Sql.Way.picked later rest) row p,
                List.occurrencesCons rest row p,
                Sql.Way.pickedPerm later rest p
          List.permTrans _ _ _ same (List.permRemoveAt rows pick row found)

--| Whichever way they come, the rows are the same rows.
theorem Sql.Way.arrangePerm ∀ (way: Sql.Way) (rows: List a): List.Perm (way.arrange rows) rows :=
  let turned: List.Perm (if way.reversed then rows.reverse else rows) rows := match way.reversed with
    | False => List.permRefl rows
    | True => List.reversePerm rows
  List.permTrans _ _ _
    (Sql.Way.pickedPerm (way.orders.head.getOr []) (if way.reversed then rows.reverse else rows))
    turned

--| Every order of the rows can be picked. Proof idea: the pick is the place
--| of the answer's first row among the rows, and the rest of the answer is
--| an order of the rows left.
theorem Sql.Way.pickedEvery ∀ [auto eq: DecEq a] (rows answer: List a)
    (same: List.Perm answer rows):
    ∃ (picks: List Nat) => Sql.Way.picked picks rows = answer :=
  match answer with
    | [] => Witness [] (List.lengthZero rows (List.permLength [] rows same).flipped)
    | [row, ..rest] =>
      match List.getOfMem rows row (List.memPerm _ _ same row (Inl byComputing)) with
        | Witness pick there =>
          let left: List.Perm rest (rows.removeAt pick) := p =>
            Nat.addCancelLeft
              (Bool.toNat (p row)) _ _
              (calc Bool.toNat (p row) + List.occurrences rest p
                _ = List.occurrences [row, ..rest] p := (List.occurrencesCons rest row p).flipped
                _ = List.occurrences rows p := same p
                _ = List.occurrences [row, ..rows.removeAt pick] p := (List.permRemoveAt rows pick row there p).flipped
                _ = Bool.toNat (p row) + List.occurrences (rows.removeAt pick) p :=
                  List.occurrencesCons (rows.removeAt pick) row p)
          match Sql.Way.pickedEvery (rows.removeAt pick) rest left with
            | Witness picks is => Witness [pick, ..picks] (rewrite there, is)

--| **No order is left out.** Whatever order a database gives a read's rows
--| in, a way gives them so, and it may be any way in all else: the same
--| `picks` serve whatever orders the other reads come in. So a theorem about
--| every way is about every order, of each read by itself.
theorem Sql.Way.arrangeEvery ∀ [auto eq: DecEq a] (rows answer: List a)
    (same: List.Perm answer rows):
    ∃ (picks: List Nat) => ∀ (way: Sql.Way) => (way.picking picks).arrange rows = answer :=
  match Sql.Way.pickedEvery rows answer same with | Witness picks is => Witness picks (way => is)

--| Every answer a database may give to a query is some way's
--| ([`Sql.Way.arrangeEvery`]): [`Sql.Query.fetchAllowed`] the other way about.
theorem Sql.Query.fetchEvery ∀ [auto eq: DecEq row] (query: Sql.Query db row) (state: db)
    (answer: List row) (allowed: query.Allows state answer):
    ∃ (picks: List Nat) => ∀ (way: Sql.Way) => query.reading.means (way.picking picks) state = answer :=
  Sql.Way.arrangeEvery (query.rows state) answer allowed

--| Every answer a database may give to a join is some way's.
theorem Sql.From.fetchEvery ∀ [auto eq: DecEq row] (from: Sql.From db row) (state: db)
    (answer: List row) (allowed: from.Allows state answer):
    ∃ (picks: List Nat) => ∀ (way: Sql.Way) => from.reading.means (way.picking picks) state = answer :=
  Sql.Way.arrangeEvery (from.rows state) answer allowed

--| Every answer a database may give to a select is some way's.
theorem Sql.Rows.fetchEvery ∀ [auto eq: DecEq row] (rows: Sql.Rows db row) (state: db)
    (answer: List row) (allowed: rows.Allows state answer):
    ∃ (picks: List Nat) => ∀ (way: Sql.Way) => rows.reading.means (way.picking picks) state = answer :=
  Sql.Way.arrangeEvery (rows.rows state) answer allowed

--| Every answer a database may give of groups is some way's.
theorem Sql.Groups.fetchEvery ∀ [auto eq: DecEq (Sql.Group k t)] (groups: Sql.Groups db k t) (state: db)
    (answer: List (Sql.Group k t)) (allowed: groups.Allows state answer):
    ∃ (picks: List Nat) => ∀ (way: Sql.Way) => groups.reading.means (way.picking picks) state = answer :=
  Sql.Way.arrangeEvery (groups.rows state) answer allowed

--| Every order of the whole rows that a database may give is some way's: any
--| that respects the order asked for, its ties in any order. Proof idea:
--| the way picks the rows in that very order, and sorting what is sorted
--| already changes nothing.
theorem Sql.Ordered.wholeEvery ∀ [auto eq: DecEq row] (ordered: Sql.Ordered db row out) (state: db)
    (whole: List row) (allowed: ordered.AllowsWhole state whole):
    ∃ (picks: List Nat) => ∀ (way: Sql.Way) => ((way.picking picks).arrange (ordered.rows state)).sortOn ordered.rank
      = whole :=
  match Sql.Way.arrangeEvery (ordered.rows state) whole allowed.left with
    | Witness picks is =>
      let sorted: whole.sortOn ordered.rank = whole :=
        List.sortWithOfSorted ordered.inOrder
          (a b c first second => Ord.isLessEqTrans (ordered.rank a) (ordered.rank b) (ordered.rank c) first second)
          whole
          allowed.right
      Witness picks (way => rewrite is way then sorted)

--| Every answer a database may give to rows in order, cut by a limit or
--| not, is some way's: [`Sql.Ordered.fetchAllowed`] the other way about.
theorem Sql.Ordered.fetchEvery ∀ [auto eq: DecEq row] (ordered: Sql.Ordered db row out) (state: db)
    (answer: List out) (allowed: ordered.Allows state answer):
    ∃ (picks: List Nat) => ∀ (way: Sql.Way) => ordered.reading.means (way.picking picks) state = answer :=
  match allowed with
    | Witness whole (Both isWhole cut) =>
      match ordered.wholeEvery state whole isWhole with
        | Witness picks is => Witness picks (way => rewrite cut then Eq.cong ordered.cut (is way))

--| Every first row a database may give is some way's, any one of those tied
--| for the first place ([`Sql.Ordered.firstTied`]).
theorem Sql.Ordered.firstEvery ∀ [auto eq: DecEq row] (ordered: Sql.Ordered db row out) (state: db)
    (answer: Option out) (allowed: ordered.AllowsFirst state answer):
    ∃ (picks: List Nat) => ∀ (way: Sql.Way) => ordered.first.means (way.picking picks) state = answer :=
  match allowed with
    | Witness whole (Both isWhole head) =>
      match ordered.wholeEvery state whole isWhole with
        | Witness picks is =>
          Witness picks (way => rewrite head then Eq.cong (whole => (ordered.one.cut whole).head) (is way))

--| Whichever way the model answers a query, it is an answer a database
--| may give: so what is proved of every allowed answer
--| ([`Sql.Query.allowedFrom`]) holds of what a handler fetched.
theorem Sql.Query.fetchAllowed ∀ (query: Sql.Query db row) (way: Sql.Way) (state: db):
    query.Allows state (query.reading.means way state) :=
  way.arrangePerm (query.rows state)

--| Whichever way the model answers a join, it is an answer a database
--| may give.
theorem Sql.From.fetchAllowed ∀ (from: Sql.From db row) (way: Sql.Way) (state: db):
    from.Allows state (from.reading.means way state) :=
  way.arrangePerm (from.rows state)

--| Whichever way the model answers a select, it is an answer a database
--| may give.
theorem Sql.Rows.fetchAllowed ∀ (rows: Sql.Rows db row) (way: Sql.Way) (state: db):
    rows.Allows state (rows.reading.means way state) :=
  way.arrangePerm (rows.rows state)

--| The model answers a one-answer read with the answer a database gives,
--| whichever way round.
theorem Sql.One.fetchAllowed ∀ (one: Sql.One db a) (way: Sql.Way) (state: db):
    one.Allows state (one.reading.means way state) :=
  byComputing

--| The first row a query answers is one of its rows.
theorem Sql.Query.firstFrom ∀ [auto eq: DecEq row] (query: Sql.Query db row) (way: Sql.Way) (state: db) (r: row)
    (found: query.first.means way state = Some r):
    r ∈ query.rows state :=
  match arranged: way.arrange (query.rows state) with
    | [head, ..rest] =>
      let same: head = r := Option.someInjective found
      List.memPerm _ _ (way.arrangePerm (query.rows state)) r (rewrite arranged, same then Inl byComputing)

--| The first row of a read by one column (`.whereIs`) is one of the rows
--| there were, and has the value asked for. For a handler that goes on to use
--| the row it found, where a rule speaks of the rows of the table:
--|
--|     let (there, itsId) := Jobs.table.all.firstWhereIs .id id way shop job found
--|
--| gives `job ∈ shop.jobs` and `job.id = id`. `query` is what the last
--| `.whereIs` narrows, so a read by two columns is
--| `(Stocks.table.all |> .whereIs .item item).firstWhereIs .room room …`. A
--| proof that names the wrong column is refused, with both columns named.
theorem Sql.Query.firstWhereIs ∀ [auto stored: Sql.Stored a] [auto eq: DecEq a] [auto same: DecEq row]
    (query: Sql.Query db row) (of: FieldOf row a) (x: a) (way: Sql.Way) (state: db) (r: row)
    (found: (query |> .whereIs of x).first.means way state = Some r):
    r ∈ query.rows state ∧ of.get r = x :=
  let (there, isIt) :=
    query.whereSound ((Sql.is x).on of) state r ((query |> .whereIs of x).firstFrom way state r found)
  (there, Sql.isSound of x r isIt)

--| Each row that a read by one column fetched is one of the rows there were,
--| and has the value asked for: [`Sql.Query.firstWhereIs`] for all the rows,
--| `(seatsOf show).fetch`.
theorem Sql.Query.readWhereIs ∀ [auto stored: Sql.Stored a] [auto eq: DecEq a] [auto same: DecEq row]
    (query: Sql.Query db row) (of: FieldOf row a) (x: a) (way: Sql.Way) (state: db) (r: row)
    (found: r ∈ (query |> .whereIs of x).reading.means way state):
    r ∈ query.rows state ∧ of.get r = x :=
  let asked := query |> .whereIs of x
  let (there, isIt) :=
    query.whereSound ((Sql.is x).on of) state r (asked.allowedFrom state _ (asked.fetchAllowed way state) r found)
  (there, Sql.isSound of x r isIt)

--| A query whose first row is `None` has no rows.
theorem Sql.Query.firstNone ∀ (query: Sql.Query db row) (way: Sql.Way) (state: db)
    (none: query.first.means way state = None):
    query.rows state = [] :=
  match arranged: way.arrange (query.rows state) with
    | [] =>
      let same := List.permLength _ _ (way.arrangePerm (query.rows state))
      List.lengthZero _ (rewrite arranged at same then same.flipped)

--| A query with at most one row has one first row, whichever way: read
--| twice, it gives the same row. `one` says that any two of its rows are
--| one, which for a read by key is [`Sql.Table.firstByKey`]'s to know.
theorem Sql.Query.firstSame ∀ [auto eq: DecEq row] (query: Sql.Query db row) (way other: Sql.Way) (state: db)
    (one: ∀ (a b ∈ query.rows state) => a = b):
    query.first.means way state = query.first.means other state :=
  match here: query.first.means way state, there: query.first.means other state with
    | None, None => byComputing
    | Some a, Some b => Eq.cong Some (one a (query.firstFrom way state a here) b (query.firstFrom other state b there))
    | None, Some b =>
      let inRows := query.firstFrom other state b there
      rewrite query.firstNone way state here at inRows then inRows.impossible
    | Some a, None =>
      let inRows := query.firstFrom way state a here
      rewrite query.firstNone other state there at inRows then inRows.impossible

--| **A row read twice by its key is the same row**, in a state whose table
--| is [`Sql.Table.Keyed`]: a database has at most one, and a rule about the
--| model says so with `keyed`. For a handler that reads it twice in one
--| transaction,
--|
--|     rewrite Bookings.table.firstByKey (.id) id way.asked way building keyed byComputing
--|
--| makes the second read the first. `isKey`, that the column is the table's
--| key, is the `byComputing`, for a table written out. Two reads that may
--| find several rows have no such law: a database may give those in two
--| orders.
theorem Sql.Table.firstByKey ∀ [auto stored: Sql.Stored k] [auto same: DecEq k] [auto eq: DecEq row]
    (table: Sql.Table db row) (of: FieldOf row k) (key: k) (way other: Sql.Way) (state: db) (keyed: table.Keyed state)
    (isKey: table.key = Sql.unique of)
    [auto present: (stored.write key).isNull = False]:
    (table.all.whereIs of key).first.means way state = (table.all.whereIs of key).first.means other state :=
  (table.all.whereIs of key).firstSame way other state (a inA b inB =>
    let (hereA, isA) := List.memFilter _ _ inA
    let (hereB, isB) := List.memFilter _ _ inB
    let keyA := Sql.isSound of key a isA
    let keyB := Sql.isSound of key b isB
    table.sameRow of keyed hereA hereB (Eq.trans keyA keyB.flipped) isKey (rewrite keyA, present))

--| A query that fetched the empty list has no rows
--| ([`Sql.Query.noneFound`] is what that says of the table).
theorem Sql.Query.fetchNone ∀ (query: Sql.Query db row) (way: Sql.Way) (state: db)
    (none: query.reading.means way state = []):
    query.rows state = [] :=
  let same := List.permLength _ _ (way.arrangePerm (query.rows state))
  List.lengthZero _ (rewrite none at same then same.flipped)

--| Whichever way the model answers the groups, it is an answer a
--| database may give.
theorem Sql.Groups.fetchAllowed ∀ (groups: Sql.Groups db k t) (way: Sql.Way) (state: db):
    groups.Allows state (groups.reading.means way state) :=
  way.arrangePerm (groups.rows state)

--| Whichever way the model breaks the ties of ordered rows, it is an
--| answer a database may give ([`Sql.Ordered.allowedFrom`]).
theorem Sql.Ordered.fetchAllowed ∀ (ordered: Sql.Ordered db row out) (way: Sql.Way) (state: db):
    ordered.Allows state (ordered.reading.means way state) :=
  let arranged := way.arrange (ordered.rows state)
  Witness
    (arranged.sortOn ordered.rank)
    (Both
      (Both
        (List.permTrans _ _ _ (List.sortOnPerm arranged ordered.rank) (way.arrangePerm (ordered.rows state)))
        (List.sortBySorted
          (first second => Ord.compare (ordered.rank first) (ordered.rank second))
          (first second => Ord.leTotal (ordered.rank first) (ordered.rank second))
          arranged))
      byComputing)

--| Whichever way the model answers the first row, it is a first row a
--| database may give, so what the laws below say of every such answer holds
--| of what a handler fetched.
theorem Sql.Ordered.firstAllowed ∀ (ordered: Sql.Ordered db row out) (way: Sql.Way) (state: db):
    ordered.AllowsFirst state (ordered.first.means way state) :=
  match ordered.one.fetchAllowed way state with
    | Witness whole (Both isWhole cut) => Witness whole (Both isWhole (Eq.cong List.head cut))

--| A first row, when there is one, is the head of the whole rows in their
--| order, as the answer shows it.
theorem Sql.Ordered.oneHead ∀ (ordered: Sql.Ordered db row out) (whole: List row) (x: out)
    (found: (ordered.one.cut whole).head = Some x):
    ∃ (r: row) => ∃ (rest: List row) => whole = [r, ..rest] ∧ ordered.shown r = x :=
  match limit: ordered.count with
    | None =>
      match whole with
        | [r, ..rest] => Witness r (Witness rest (Both byComputing (Option.someInjective found)))
    | Some (Succ n) =>
      match whole with
        | [r, ..rest] => Witness r (Witness rest (Both byComputing (Option.someInjective found)))

--| **What `.first` promises**: the row a database gives is one that no row
--| comes before in the order, as the answer shows it. Of rows that are
--| tied for the first place it is one, and which isn't said
--| ([`Sql.Ordered.firstTied`]).
--|
--| The proof: the row is the head of the whole rows sorted by the order,
--| and the head of a sorted list may come before all of it.
theorem Sql.Ordered.firstBefore ∀ [auto eq: DecEq row] (ordered: Sql.Ordered db row out) (state: db)
    (x: out) (allowed: ordered.AllowsFirst state (Some x)):
    ∃ (r ∈ ordered.rows state) => ordered.shown r = x
      ∧ ∀ (other ∈ ordered.rows state) => ordered.inOrder r other = True :=
  match allowed with
    | Witness whole (Both isWhole head) =>
      match ordered.oneHead whole x head.flipped with
        | Witness r (Witness rest (Both same shown)) =>
          let sorted: List.Sorted ordered.inOrder [r, ..rest] :=
            Eq.subst (List.Sorted ordered.inOrder) same isWhole.right
          (
            r,
            List.memPerm whole _ isWhole.left r (rewrite same then Inl byComputing),
            Both shown (other member =>
              let there: other ∈ [r, ..rest] :=
                Eq.subst
                  (whole => other ∈ whole)
                  same
                  (List.memPerm _ whole (List.permSym whole _ isWhole.left) other member)
              List.sortedFirstLe ordered.inOrder
                (a => rewrite Ord.compareSelf (ordered.rank a))
                (a b c first second =>
                  Ord.isLessEqTrans (ordered.rank a) (ordered.rank b) (ordered.rank c) first second)
                r
                other
                rest
                sorted
                there)
          )

--| The first row an order answers is one of its rows, as the answer shows
--| it: [`Sql.Query.firstFrom`] for rows in order.
theorem Sql.Ordered.firstFrom ∀ [auto eq: DecEq row] (ordered: Sql.Ordered db row out) (way: Sql.Way)
    (state: db) (x: out)
    (found: ordered.first.means way state = Some x):
    ∃ (r ∈ ordered.rows state) => ordered.shown r = x :=
  match ordered.firstBefore state x (rewrite <- found then ordered.firstAllowed way state) with
    | (r, inRows, Both shown _) => (r, inRows, shown)

--| Where a database may answer `None` there are no rows, unless `limit 0`
--| was asked.
theorem Sql.Ordered.noFirst ∀ (ordered: Sql.Ordered db row out) (state: db)
    (some: ordered.count ≠ Some 0) (allowed: ordered.AllowsFirst state None):
    ordered.rows state = [] :=
  match allowed with
    | Witness whole (Both isWhole head) =>
      match whole with
        | [] => List.lengthZero _ (List.permLength [] _ isWhole.left).flipped
        | [r, ..rest] =>
          match limit: ordered.count with
            | Some Zero => (some limit).impossible

--| An order whose first row is `None` has no rows, unless `limit 0` was
--| asked: [`Sql.Query.firstNone`] for rows in order.
theorem Sql.Ordered.firstNone ∀ (ordered: Sql.Ordered db row out) (way: Sql.Way) (state: db)
    (some: ordered.count ≠ Some 0)
    (none: ordered.first.means way state = None):
    ordered.rows state = [] :=
  ordered.noFirst state some (rewrite <- none then ordered.firstAllowed way state)

--| A row that no row comes before may be the first a database gives. So of
--| several tied for the first place each may be, and a program that needs a
--| certain one orders by a key as well.
--|
--| Which of them the model gives is its [`Sql.Way`]'s to say, and for each
--| there is a way that gives it ([`Sql.Ordered.firstEvery`]).
--|
--| The proof: that row, then the others sorted, is an order the whole rows
--| may come in.
theorem Sql.Ordered.firstTied ∀ [auto eq: DecEq row] (ordered: Sql.Ordered db row out) (state: db) (r: row)
    (some: ordered.count ≠ Some 0)
    (inRows: r ∈ ordered.rows state)
    (before: ∀ (other ∈ ordered.rows state) => ordered.inOrder r other = True):
    ordered.AllowsFirst state (Some (ordered.shown r)) :=
  let others := (ordered.rows state).removeFirst r
  let rest := others.sortOn ordered.rank
  let perm: List.Perm rest others := List.sortOnPerm others ordered.rank
  let longer: List.Perm [r, ..rest] [r, ..others] := p =>
    rewrite List.occurrencesCons rest r p, List.occurrencesCons others r p, perm p
  let whole: List.Perm [r, ..rest] (ordered.rows state) := List.permTrans _ _ _ longer (List.permRemoveFirst _ r inRows)
  let sorted: List.Sorted ordered.inOrder rest :=
    List.sortBySorted
      (first second => Ord.compare (ordered.rank first) (ordered.rank second))
      (first second => Ord.leTotal (ordered.rank first) (ordered.rank second))
      others
  let head: List.LeHead ordered.inOrder r rest := match same: rest with
    | [] => byComputing
    | [next, ..more] => before next (List.memPerm _ _ whole next (Inr (Inl byComputing)))
  Witness
    [r, ..rest]
    (Both
      (Both whole (Both head sorted))
      (match limit: ordered.count with
        | None => byComputing
        | Some Zero => (some limit).impossible
        | Some (Succ n) => byComputing))

--| Where one row comes before every other, it is the first, on every
--| database. An order that ends with a key has such a row whenever it has
--| any.
theorem Sql.Ordered.firstOnly ∀ [auto eq: DecEq row] (ordered: Sql.Ordered db row out) (state: db)
    (r: row) (answer: Option out)
    (some: ordered.count ≠ Some 0)
    (inRows: r ∈ ordered.rows state)
    (alone: ∀ (other ∈ ordered.rows state) => ordered.inOrder other r = True → other = r)
    (allowed: ordered.AllowsFirst state answer):
    answer = Some (ordered.shown r) :=
  match answer with
    | None => rewrite ordered.noFirst state some allowed at inRows then inRows.impossible
    | Some x =>
      match ordered.firstBefore state x allowed with
        | (first, there, Both shown before) => rewrite <- shown, alone first there (before r inRows)

--| `.any` says whether there is a first row.
theorem Sql.Ordered.anyIsFirst ∀ (ordered: Sql.Ordered db row out) (way: Sql.Way) (state: db):
    ordered.any.value state = (ordered.first.means way state).isSome :=
  match ordered.firstAllowed way state with
    | Witness whole (Both isWhole head) =>
      let long := List.permLength whole _ isWhole.left
      rewrite head then
        match limit: ordered.count with
          | None =>
            match whole, rows: ordered.rows state with
              | [], [] => byComputing
              | [_, .._], [_, .._] => byComputing
          | Some Zero => byComputing
          | Some (Succ n) =>
            match whole, rows: ordered.rows state with
              | [], [] => byComputing
              | [_, .._], [_, .._] => byComputing

--| A read under the model is the read's meaning, and changes nothing.
theorem Sql.fetchOnModel ∀ (reading: Sql.Reading db a) (way: Sql.Way) (state: db):
    Sql.onModel state way (() => Fail.toResult (() => reading.fetch)) = (state, Ok (reading.means way state)) :=
  byComputing

--| A write under the model leaves what the write leaves, and answers
--| whether it was saved. It never fails there: the `Fail` in `save` is a
--| real database's.
theorem Sql.saveOnModel ∀ (write: Sql.Write db) (way: Sql.Way) (state: db):
    Sql.onModel state way (() => Fail.toResult (() => write.save))
      = (write.leaves state, Ok ((write.apply state).map (_ => ()))) :=
  match applied: write.apply state with
    | Ok after => byComputing
    | Err clash => byComputing

--| An add under the model is [`Sql.Add.onModel`]: the state it leaves and
--| the number, or the state as it was and the refusal. It never fails
--| there.
theorem Sql.addOnModel ∀ (add: Sql.Add db) (way: Sql.Way) (state: db):
    Sql.onModel state way (() => Fail.toResult (() => add.save))
      = match add.onModel way state with
        | Ok saved => (saved.snd, Ok (Ok saved.fst))
        | Err clash => (state, Ok (Err clash)) :=
  match ran: add.onModel way state with
    | Ok saved => byComputing
    | Err clash => byComputing

--| The number the model makes for an add is one no row has.
theorem Sql.Way.numberFresh ∀ (way: Sql.Way) (add: Sql.Add db) (state: db):
    add.fresh state (way.number add state) = True :=
  match found: way.numbers.find (add.fresh state) with
    | None => add.aboveFresh state way.gap
    | Some key => (List.findSome way.numbers (add.fresh state) key found).left

--| So whatever the model answers an add is an answer a database may
--| give ([`Sql.Add.Allows`]).
theorem Sql.addOnModelAllowed ∀ (add: Sql.Add db) (way: Sql.Way) (state: db):
    add.Allows state (add.onModel way state) :=
  add.numberedAllowed (way.number add state) state (way.numberFresh add state)

--| **And every answer a database may give an add is one the model gives,
--| some way**: whichever way it answers so far and whatever numbers it is
--| to make `later`, there is a number to put before them. With
--| [`Sql.Way.next`], which leaves `later`, that is so of each of several
--| adds in turn. So a theorem about every `way` leaves out no number.
theorem Sql.Add.onModelEvery ∀ (add: Sql.Add db) (way: Sql.Way) (state: db)
    (outcome: Result (Nat, db) Sql.Clash) (allowed: add.Allows state outcome):
    ∃ (key: Nat) => ∀ (later: List Nat) => add.onModel { way | numbers = [key, ..later] } state = outcome :=
  match add.allowedNumbered state outcome allowed with
    | Witness key (Both fresh same) => Witness key (later => rewrite fresh then same)

--| An add the model saved was saved as a database may save it: with a
--| number no row had, whichever number that is. So what is proved of the
--| add for every such number ([`Sql.Add.Allows`], [`Sql.Add.savedIs`])
--| holds of what a handler saved, and a proof about the handler needn't
--| say how the model chose.
theorem Sql.Add.onModelSaved ∀ (add: Sql.Add db) (way: Sql.Way) (state after: db) (key: Nat)
    (ran: add.onModel way state = Ok (key, after)):
    add.Allows state (Ok (key, after)) :=
  let allowed := Sql.addOnModelAllowed add way state
  rewrite ran at allowed then allowed

--| For this library's tests: a transaction that saves `write` and then
--| throws.
def Sql.Example.saveThenRefuse (write: Sql.Write db): {Sql db, Fail, Throw Text} () := Sql.transaction (() =>
  let _ := write.save
  Throw.throw "no")

--| For this library's tests: a transaction that saves `write` and then
--| fails.
def Sql.Example.saveThenFail (write: Sql.Write db): {Sql db, Fail, Throw Text} () := Sql.transaction (() =>
  let _ := write.save
  Fail.fail "stop")

--| For this library's tests: adds the pair `{ a, b = None }` to
--| [`Sql.Example.table`].
def Sql.Example.add (a: Nat): {Sql (List Sql.Example.Pair), Fail} () :=
  let _ := (Sql.Example.table.insert { a, b = None }).save
  ()

--| For this library's tests: a transaction that adds 1, then in a
--| transaction of its own adds 2 and throws, then adds 3: what the inner
--| one came to.
def Sql.Example.nested (): {Sql (List Sql.Example.Pair), Fail, Throw Text} Result () Text := Sql.transaction (() =>
  Sql.Example.add 1
  let inner := Throw.toResult (() => Sql.Example.saveThenRefuse (Sql.Example.table.insert { a = 2, b = None }))
  Sql.Example.add 3
  inner)

--| For this library's tests: in a transaction, the `b` of the pair whose
--| `a` is given, or a refusal when there is none.
def Sql.Example.bOf (a: Nat): {Sql (List Sql.Example.Pair), Fail, Throw Text} Option Nat := Sql.transaction (() =>
  match (Sql.Example.table.all |> .where Sql.Example.a (Sql.is a)).fetch with
    | [] => Throw.throw "none"
    | [found, .._] => found.b)

--| A transaction that throws leaves the model as it found it, whatever
--| it saved first.
theorem Sql.transactionRefusedExample ∀ (write: Sql.Write db) (way: Sql.Way) (state: db):
    (Sql.onModel state way (() => Fail.toResult (() => Throw.toResult (() => Sql.Example.saveThenRefuse write)))).fst
      = state :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match applied: write.apply state with
          | Ok after => byComputing
          | Err clash => byComputing

--| For this library's tests: a handler that answers every read with the
--| given heading and rows, as a database would, and saves nothing.
def Sql.Example.answering (heading: List (Text, Nat)) (rows: List (List (Option Text))) (prog: () → {Sql db | e} a):
    {e} a :=
  handle prog() with
    | return result => result
    | Sql.ask statement, resume => resume (Cells heading rows)
    | Sql.write write, resume => resume (Ok (Ok ()))
    | Sql.add add, resume => resume (Ok (Ok 0))
    | Sql.mark mark, resume => resume (Ok ())

test "Sql: an unordered fetch comes the model's way round, and an ordered one doesn't" :=
  let all := Sql.Example.table.all
  (Sql.onModel Sql.Example.rows Kept (() => Fail.toResult (() => all.fetch.map .a))).snd == Ok [1, 2, 3, 4, 5]
    ∧ (Sql.onModel Sql.Example.rows Reversed (() => Fail.toResult (() => all.fetch.map .a))).snd == Ok [5, 4, 3, 2, 1]
    ∧ (Sql.onModel Sql.Example.rows Reversed (() => Fail.toResult (() => (all.orderBy Sql.Example.a).fetch.map .a))).snd
      == Ok [1, 2, 3, 4, 5]

test "Sql: tied rows of an order come either way round" :=
  let tied := Sql.Example.table.all |> .where Sql.Example.b (Sql.is (Some 1)) |> .orderBy Sql.Example.b
  (Sql.onModel Sql.Example.rows Kept (() => Fail.toResult (() => tied.fetch.map .a))).snd == Ok [2, 3]
    ∧ (Sql.onModel Sql.Example.rows Reversed (() => Fail.toResult (() => tied.fetch.map .a))).snd == Ok [3, 2]

test "Sql: a way puts any of three tied rows first, and gives each read of a transaction an order of its own" :=
  let rows: List Sql.Example.Pair := [{ a = 1, b = Some 1 }, { a = 2, b = Some 1 }, { a = 3, b = Some 1 }]
  let tied := Sql.Example.table.all.orderBy Sql.Example.b
  let twice := (orders: List (List Nat)) =>
    let way: Sql.Way := { reversed = False, orders }
    let read := () => Sql.transaction (() => (tied.first.fetch.map .a, tied.fetch.map .a))
    (Sql.onModel rows way (() => Fail.toResult (() => Throw.toResult [err := Text] read))).snd
  twice [[1]] == Ok (Ok (Some 2, [1, 2, 3]))
    ∧ twice [[2], [1]] == Ok (Ok (Some 3, [2, 1, 3]))
    ∧ twice [[], [2, 1, 0]] == Ok (Ok (Some 1, [3, 2, 1]))
    ∧ twice [[7, 1]] == twice [[1]]

test "Sql: the first of an order is sent with limit 1, a tied one coming either way round" :=
  let all := Sql.Example.table.all
  let tied := all.where Sql.Example.b (Sql.is (Some 1)) |> .orderBy Sql.Example.b
  let last := tied.thenBy (Sql.descending Sql.Example.a)
  let none := all.where Sql.Example.a (Sql.is 9) |> .orderBy Sql.Example.a
  let asked := (way: Sql.Way) =>
    (Sql.onModel Sql.Example.rows way (() =>
      Fail.toResult (() =>
        (
          tied.first.fetch.map .a,
          last.first.fetch.map .a,
          none.first.fetch.map .a,
          (last.limit 0).first.fetch.map .a,
          (tied.any.fetch, none.any.fetch, (tied.limit 0).any.fetch)
        )))).snd
  let sent := "from \"pairs\" where \"b\" = $1"
  asked Kept == Ok (Some 2, Some 3, None, None, (True, False, False))
    ∧ asked Reversed == Ok (Some 3, Some 3, None, None, (True, False, False))
    ∧ last.first.statement == (last.limit 1).statement
    ∧ (last.limit 5).first.statement == (last.limit 1).statement
    ∧ last.first.statement
      == { text = "select \"a\", \"b\" ${sent} order by \"b\", \"a\" desc limit $2", values = [Whole 1, Whole 1] }
    ∧ last.any.statement == { text = "select exists (select 1 ${sent})", values = [Whole 1] }
    ∧ (last.limit 0).any.statement
      == { text = "select exists (select 1 ${sent} limit $2)", values = [Whole 1, Whole 0] }

test "Sql: a join, chosen columns, a total and groups are fetched" :=
  let all := Sql.Example.table.all
  let outcome := Sql.onModel Sql.Example.rows Kept (() =>
    Fail.toResult (() =>
      (
        (all.join all Sql.Example.above).fetch.map (pair => (pair.left.a, pair.right.a)),
        (all.select (Sql.Choice.of ((a: Nat) => a) |> .with (Sql.the Sql.Example.a))).fetch,
        (all.total Sql.count).fetch,
        (all.ordered (Sql.descending Sql.Example.a) |> .limit 2).fetch.map .a,
        (all.groupBy (Sql.the Sql.Example.b) Sql.count).fetch.length
      )))
  outcome.snd == Ok ([(2, 1), (3, 1)], [1, 2, 3, 4, 5], 5, [5, 4], 3)

test "Sql: any and a total fetch one answer, and a read by key one row or none" :=
  let all := Sql.Example.table.all
  let outcome := Sql.onModel Sql.Example.rows Reversed (() =>
    Fail.toResult (() =>
      (
        (all.where Sql.Example.a (Sql.is 2)).any.fetch,
        (all.where Sql.Example.a (Sql.is 9)).any.fetch,
        (all.total Sql.count).fetch,
        (all.where Sql.Example.a (Sql.is 2)).first.fetch.map .a,
        (all.where Sql.Example.a (Sql.is 9)).first.fetch.map .a
      )))
  outcome.snd == Ok (True, False, 5, Some 2, None)

test "Sql: a one-answer read of a database's rows wants exactly one" :=
  let count := (Sql.Example.table.all.total Sql.count).reading
  let heading := [("count", 20)]
  count.read heading [[Some "5"]] == Ok 5
    ∧ (count.read heading []).mapError (.wrong) == Err (Sql.Wrong.NotOne 0)
    ∧ (count.read heading [[Some "5"], [Some "6"]]).mapError (.wrong) == Err (Sql.Wrong.NotOne 2)
    ∧ ((Sql.Example.table.all.where Sql.Example.a (Sql.is 9)).first.read [("a", 20), ("b", 20)] []).isOk

test "Sql: a saved write changes the model, a refused one doesn't" :=
  Sql.onModel [{ a = 1, b = None }] Kept (() =>
    Fail.toResult (() =>
      ((Sql.Example.table.insert { a = 2, b = None }).save, (Sql.Example.table.insert { a = 1, b = Some 4 }).save)))
    == ([{ a = 2, b = None }, { a = 1, b = None }], Ok (Ok (), Err (Sql.Clash.Taken "pairs")))

test "Sql: a transaction that throws takes back what it saved; one inside another takes back only its own" :=
  Sql.onModel [] Kept (() => Fail.toResult (() => Throw.toResult Sql.Example.nested))
    == ([{ a = 3, b = None }, { a = 1, b = None }], Ok (Ok (Err "no")))
    ∧ Sql.onModel [{ a = 7, b = None }] Kept (() =>
      Fail.toResult (() =>
        Throw.toResult (() => Sql.Example.saveThenRefuse (Sql.Example.table.insert { a = 1, b = None }))))
      == ([{ a = 7, b = None }], Ok (Err "no"))

test "Sql: a failure in a transaction takes back what it saved, and is still a failure" :=
  Sql.onModel [] Kept (() =>
    Fail.toResult (() =>
      Throw.toResult (() => Sql.Example.saveThenFail (Sql.Example.table.insert { a = 1, b = None }))))
    == ([], Err "stop")

test "Sql: what was sent is recorded, with a transaction's edges" :=
  (Sql.onModel [] Kept (() =>
    Sql.recording (() => Fail.toResult (() => Throw.toResult (() => Sql.Example.bOf 1))))).snd.fst
    == ["begin", "select \"a\", \"b\" from \"pairs\" where \"a\" = $1", "take back"]

test "Sql: a database's rows are read back, and a row that doesn't read is a failure that names the column" :=
  let all := Sql.Example.table.all
  let heading := [("a", 20), ("b", 20)]
  Sql.Example.answering heading [[Some "2", Some "1"], [Some "5", None]] (() => Fail.toResult (() => all.fetch))
    == Ok [{ a = 2, b = Some 1 }, { a = 5, b = None }]
    ∧ Sql.Example.answering heading [[None, None]] (() => Fail.toResult (() => all.fetch))
      == Err "the database's answer doesn't read: pairs.a: a null, and the type here is not an Option"

test "Sql: on the model an add answers a number no row has, a different one each way, and its sending is recorded" :=
  let add :=
    Sql.Example.numbered.add (a => { a, b = Some 5 }) |> .then (a => Sql.Example.numbered.change { a, b = Some a })
  let saved: Sql.Way → (List Sql.Example.Pair, Result (Result Nat Sql.Clash) Text) := way =>
    Sql.onModel [{ a = 1, b = None }] way (() => Fail.toResult (() => add.save))
  saved Kept == ([{ a = 2, b = Some 2 }, { a = 1, b = None }], Ok (Ok 2))
    ∧ saved Reversed == ([{ a = 3, b = Some 3 }, { a = 1, b = None }], Ok (Ok 3))
    ∧ (Sql.onModel [{ a = 1, b = None }] Kept (() =>
      Sql.recording (() => Fail.toResult (() => add.save)))).snd.fst.length
      == 3

--| For this library's tests: the numbers two adds of a transaction make.
def Sql.Example.twoNumbers (): {Sql (List Sql.Example.Pair), Fail, Throw Text} (Nat, Nat) := Sql.transaction (() =>
  let add := Sql.Example.numbered.add (a => { a, b = None })
  match add.save, add.save with
    | Ok first, Ok second => (first, second)
    | _, _ => Throw.throw "refused")

test "Sql: a way gives each add its number, passing over one a row has, and one above the rows' when there is none left" :=
  let numbers: List Nat → Result (Result (Nat, Nat) Text) Text := numbers =>
    let way: Sql.Way := { reversed = False, numbers }
    (Sql.onModel [{ a = 1, b = None }] way (() => Fail.toResult (() => Throw.toResult Sql.Example.twoNumbers))).snd
  numbers [7, 3] == Ok (Ok (7, 3))
    ∧ numbers [7, 8, 9] == Ok (Ok (7, 8))
    ∧ numbers [1, 7] == Ok (Ok (7, 9))
    ∧ numbers [7, 7] == Ok (Ok (7, 9))
    ∧ numbers [] == Ok (Ok (2, 4))
