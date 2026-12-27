-- That an order which ends in a table's key leaves no two rows level, for the
-- law about pages (Sql/PagingLaws.sw): found from how the query and its order
-- are written, for a table that keeps its key (Sql/Keyed.sw).
namespace Sql

--| That a query's rows are those of the table that pass something: so it is of
--| `table.all` with any filters, those that a request may leave out included
--| ([`Sql.Query.whereGiven`]). Nobody writes this fact: the laws that need it,
--| [`Sql.Table.noneLevel`] and [`Sql.Table.pagesAreAll`], look for it by
--| computing.
type Sql.Query.Narrows (db: Type) (row: Type) (table: Sql.Table db row) (query: Sql.Query db row): Prop = {
  kept: ∀ (state: db) => ∃ (keep: row → Bool) => query.rows state = (table.rows state).filter keep
}

--| One more filter, `more`, on a query that has some.
theorem Sql.Query.narrowsMore ∀ [table: Sql.Table db row] [query next: Sql.Query db row]
    (before: Sql.Query.Narrows db row table query) (more: db → row → Bool)
    (is: next.rows = (state => (query.rows state).filter (more state))):
    Sql.Query.Narrows db row table next :=
  {
    kept = state =>
      let Witness keep same := before.kept state
      Witness _ (rewrite is, same then List.filterFilter _ _ _)
  }

--| All the rows.
instance Sql.Query.decNarrowsAll [table: Sql.Table db row]: Decidable (Sql.Query.Narrows db row table table.all) := {
  holds = True,
  sound = yes => { kept = state => Witness (_ => True) (List.filterAll _ _ (_ _ => byComputing)).flipped },
  complete = given => byComputing
}

--| By a condition: `.whereThat`, `.where` and `.whereIs`.
instance Sql.Query.decNarrowsThat [table: Sql.Table db row] [query: Sql.Query db row] [condition: Sql.Condition row]
    [auto before: Sql.Query.Narrows db row table query]:
    Decidable (Sql.Query.Narrows db row table (query.whereThat condition)) :=
  {
    holds = True,
    sound = yes => Sql.Query.narrowsMore before (_ => condition.holds) byComputing,
    complete = given => byComputing
  }

--| By a test of a field that may be left out.
instance Sql.Query.decNarrowsGiven [table: Sql.Table db row] [query: Sql.Query db row] [of: FieldOf row a]
    [check: b → Sql.Test a] [value: Option b]
    [auto before: Sql.Query.Narrows db row table query]:
    Decidable (Sql.Query.Narrows db row table (query.whereGiven of check value)) :=
  {
    holds = True,
    sound = yes =>
      match value with
        | None => before
        | Some value => Sql.Query.narrowsMore before (_ => ((check value).on of).holds) byComputing,
    complete = given => byComputing
  }

--| By a condition that may be left out.
instance Sql.Query.decNarrowsThatGiven [table: Sql.Table db row] [query: Sql.Query db row]
    [condition: b → Sql.Condition row] [value: Option b]
    [auto before: Sql.Query.Narrows db row table query]:
    Decidable (Sql.Query.Narrows db row table (query.whereThatGiven condition value)) :=
  {
    holds = True,
    sound = yes =>
      match value with
        | None => before
        | Some value => Sql.Query.narrowsMore before (_ => (condition value).holds) byComputing,
    complete = given => byComputing
  }

--| By the rows of another table that go with a row.
instance Sql.Query.decNarrowsAny [table: Sql.Table db row] [query: Sql.Query db row]
    [others: Sql.Query db other] [on: Sql.On row other]
    [auto before: Sql.Query.Narrows db row table query]:
    Decidable (Sql.Query.Narrows db row table (query.whereAny others on)) :=
  {
    holds = True,
    sound = yes => Sql.Query.narrowsMore before (state r => (others.rows state).any (on.matches r)) byComputing,
    complete = given => byComputing
  }

--| By there being none.
instance Sql.Query.decNarrowsNone [table: Sql.Table db row] [query: Sql.Query db row]
    [others: Sql.Query db other] [on: Sql.On row other]
    [auto before: Sql.Query.Narrows db row table query]:
    Decidable (Sql.Query.Narrows db row table (query.whereNone others on)) :=
  {
    holds = True,
    sound = yes => Sql.Query.narrowsMore before (state r => !((others.rows state).any (on.matches r))) byComputing,
    complete = given => byComputing
  }

--| That the rows in an order are those of the table that pass something: the
--| order is of a query that [`Sql.Query.Narrows`] is true of.
type Sql.Ordered.Narrows (db: Type) (row: Type) (out: Type)
    (table: Sql.Table db row) (ordered: Sql.Ordered db row out): Prop = {
  kept: ∀ (state: db) => ∃ (keep: row → Bool) => ordered.rows state = (table.rows state).filter keep
}

--| A query's rows in one order.
instance Sql.Ordered.decNarrowsOrdered [table: Sql.Table db row] [query: Sql.Query db row] [order: Sql.Order row]
    [auto narrows: Sql.Query.Narrows db row table query]:
    Decidable (Sql.Ordered.Narrows db row row table (query.ordered order)) :=
  { holds = True, sound = yes => { kept = narrows.kept }, complete = given => byComputing }

--| And in one more.
instance Sql.Ordered.decNarrowsThenBy [table: Sql.Table db row] [ordered: Sql.Ordered db row out] [order: Sql.Order row]
    [auto before: Sql.Ordered.Narrows db row out table ordered]:
    Decidable (Sql.Ordered.Narrows db row out table (ordered.thenBy order)) :=
  { holds = True, sound = yes => { kept = before.kept }, complete = given => byComputing }

--| Only some values of each.
instance Sql.Ordered.decNarrowsSelect [table: Sql.Table db row]
    [ordered: Sql.Ordered db row any] [choice: Sql.Choice row out]
    [auto before: Sql.Ordered.Narrows db row any table ordered]:
    Decidable (Sql.Ordered.Narrows db row out table (ordered.select choice)) :=
  { holds = True, sound = yes => { kept = before.kept }, complete = given => byComputing }

--| That no two values of a type share a place in its order. It is found for
--| the library's types that hold a number, a moment or a day; for a key of a
--| type of your own, write the instance beside its [`Sql.Ranked`], by
--| [`Sql.Ranked.apartThrough`] where that is by [`Sql.Ranked.through`].
type Sql.Ranked.Apart (a: Type) (ranked: Sql.Ranked a): Prop = {
  apart: ∀ (x y: a) => ranked.rank x = ranked.rank y → x = y
}

--| Places of one number.
theorem Sql.Ranked.oneNumber ∀ [m n: Int] [g h: Nat] (same: (g, [m]) = (h, [n])): m = n :=
  List.consInjectiveHead (Eq.cong (.snd) same)

instance Sql.Ranked.decApartNat: Decidable (Sql.Ranked.Apart Nat Sql.Ranked.nat) := {
  holds = True,
  sound = yes => { apart = x y same => Int.ofNatInjective x y (Sql.Ranked.oneNumber same) },
  complete = given => byComputing
}

instance Sql.Ranked.decApartInt: Decidable (Sql.Ranked.Apart Int Sql.Ranked.int) :=
  { holds = True, sound = yes => { apart = x y same => Sql.Ranked.oneNumber same }, complete = given => byComputing }

instance Sql.Ranked.decApartSafeNat: Decidable (Sql.Ranked.Apart SafeNat Sql.Ranked.safeNat) := {
  holds = True,
  sound = yes => { apart = x y same => SafeNat.ext _ _ (Int.ofNatInjective _ _ (Sql.Ranked.oneNumber same)) },
  complete = given => byComputing
}

instance Sql.Ranked.decApartSafeInt: Decidable (Sql.Ranked.Apart SafeInt Sql.Ranked.safeInt) := {
  holds = True,
  sound = yes => { apart = x y same => SafeInt.ext _ _ (Sql.Ranked.oneNumber same) },
  complete = given => byComputing
}

instance Sql.Ranked.decApartInstant: Decidable (Sql.Ranked.Apart Instant Sql.Ranked.instant) := {
  holds = True,
  sound = yes => { apart = x y same => Eq.cong Instant.ofMicros (Sql.Ranked.oneNumber same) },
  complete = given => byComputing
}

instance Sql.Ranked.decApartDate: Decidable (Sql.Ranked.Apart Date Sql.Ranked.date) := {
  holds = True,
  sound = yes => { apart = x y same => Eq.cong (days => ({ days }: Date)) (Sql.Ranked.oneNumber same) },
  complete = given => byComputing
}

--| That no two values of a type of your own share a place, where its order is by
--| [`Sql.Ranked.through`]: values that are written alike are one value, by the
--| law of [`Sql.Stored`]. So a list that ends its order in a `RiderId` can be
--| read in pages ([`Sql.Table.pagesAreAll`]).
--|
--|   import Std (Decidable, List, Nat, Sql, byComputing)
--|
--|   type RiderId = new Nat
--|   instance RiderId.stored: Sql.Stored RiderId := Sql.Stored.through (.value) RiderId (id => byComputing)
--|   instance RiderId.ranked: Sql.Ranked RiderId := Sql.Ranked.through (.value) (id => byComputing)
--|   instance RiderId.apart: Decidable (Sql.Ranked.Apart RiderId RiderId.ranked) :=
--|     Sql.Ranked.apartThrough RiderId.value (id => byComputing)
--|
--|   @[sql]
--|   type Rider = { id: RiderId, club: Nat }
--|
--|   type Tour = { riders: List Rider }
--|
--|   def Riders.table: Sql.Table Tour Rider := Sql.table .riders (key := .id)
--|
--|   def byClub: Sql.Ordered Tour Rider Rider := Riders.table.all.orderBy .club |> .thenBy (Sql.ascending .id)
--|
--|   theorem everyPage ∀ (tour: Tour) (size: Nat) (some: 0 < size) (keyed: Riders.table.Keyed tour):
--|       (byClub.pages tour size (byClub.rows tour).length).concat = byClub.run tour :=
--|     Riders.table.pagesAreAll .id keyed byClub byComputing (_ => byComputing) byComputing some (Nat.leRefl _)
--|
--| `to` and `same` are those given to `through`. Write `to` with its type, as
--| `RiderId.value`: a bare `(.value)` doesn't say which type the order is from.
def Sql.Ranked.apartThrough [auto stored: Sql.Stored a] [auto held: Sql.Stored b] [auto ranked: Sql.Ranked b]
    [auto apart: Sql.Ranked.Apart b ranked] (to: a → b)
    (same: ∀ (x: a) => (stored.kind, stored.write x) = (held.kind, held.write (to x))):
    Decidable (Sql.Ranked.Apart a (Sql.Ranked.through to same)) :=
  {
    holds = True,
    sound = yes =>
      {
        apart = x y level =>
          let together: to x = to y := apart.apart (to x) (to y) level
          let written: stored.write x = stored.write y :=
            rewrite Eq.cong (.snd) (same x), Eq.cong (.snd) (same y), together
          Result.okInjective (Eq.trans (stored.back x).flipped (rewrite written then stored.back y))
      },
    complete = given => byComputing
  }

--| Values with one place going up, or one going down, have one place.
theorem Sql.Ranked.placeSame ∀ [ranked: Sql.Ranked a] (down: Bool) (x y: a)
    (same: Sql.Ranked.place down x = Sql.Ranked.place down y):
    ranked.rank x = ranked.rank y :=
  match atX: ranked.rank x, atY: ranked.rank y, down with
    | (_, _), (_, _), False =>
      let group := Int.ofNatInjective _ _ (Eq.cong (.fst) same)
      rewrite group, Eq.cong (.snd) same
    | (groupX, placeX), (groupY, placeY), True =>
      let turned: 0 - groupX.toInt = 0 - groupY.toInt := Eq.cong (.fst) same
      let group: groupX = groupY := arithmetic
      let place: placeX = placeY := List.mapInjective (n => 0 - n) (a b flipped => arithmetic) _ _ (Eq.cong (.snd) same)
      rewrite group, place

--| Texts with one place by code point are one text.
theorem Sql.codePointsSame ∀ (x y: Text) (same: Sql.codePoints x = Sql.codePoints y): x = y :=
  let (chars, _) := List.snocInjective _ _ _ _ same
  Text.toListInjective x y (List.mapInjective (.toNat.toInt + 1) (a b more => Char.ext a b (arithmetic)) _ _ chars)

--| The same going up or down.
theorem Sql.ByCodePoint.placeSame ∀ (down: Bool) (x y: Text)
    (same: Sql.ByCodePoint.place down (Some x) = Sql.ByCodePoint.place down (Some y)):
    x = y :=
  let place := Sql.Ranked.placeSame [ranked := Sql.Worded.ranked [a := Option Text]] down (Some x) (Some y) same
  Sql.codePointsSame x y (Eq.cong (.snd) place)

--| That rows level in one column of an order have one value in the field `of`:
--| so it is of the order by that field, up or down, and of a text's by code
--| point.
type Sql.Order.Tells (row: Type) (k: Type) (order: Sql.Order row) (of: FieldOf row k): Prop = {
  tells: ∀ (first second: row) => order.rank first = order.rank second → of.get first = of.get second
}

instance Sql.Order.decTellsAscending [auto stored: Sql.Stored k] [auto ranked: Sql.Ranked k] [of: FieldOf row k]
    [auto apart: Sql.Ranked.Apart k ranked]:
    Decidable (Sql.Order.Tells row k (Sql.ascending of) of) :=
  {
    holds = True,
    sound = yes => { tells = first second same => apart.apart _ _ (Sql.Ranked.placeSame False _ _ same) },
    complete = given => byComputing
  }

instance Sql.Order.decTellsDescending [auto stored: Sql.Stored k] [auto ranked: Sql.Ranked k] [of: FieldOf row k]
    [auto apart: Sql.Ranked.Apart k ranked]:
    Decidable (Sql.Order.Tells row k (Sql.descending of) of) :=
  {
    holds = True,
    sound = yes => { tells = first second same => apart.apart _ _ (Sql.Ranked.placeSame True _ _ same) },
    complete = given => byComputing
  }

instance Sql.Order.decTellsTextAscending [of: FieldOf row Text]:
    Decidable (Sql.Order.Tells row Text (Sql.byCodePoint of).ascending of) :=
  {
    holds = True,
    sound = yes => { tells = first second same => Sql.ByCodePoint.placeSame False _ _ same },
    complete = given => byComputing
  }

instance Sql.Order.decTellsTextDescending [of: FieldOf row Text]:
    Decidable (Sql.Order.Tells row Text (Sql.byCodePoint of).descending of) :=
  {
    holds = True,
    sound = yes => { tells = first second same => Sql.ByCodePoint.placeSame True _ _ same },
    complete = given => byComputing
  }

--| That rows level in every column of an order have one value in the field
--| `of`: one of its columns, the last as a rule, is by that field.
type Sql.Ordered.Tells (db: Type) (row: Type) (out: Type) (k: Type)
    (ordered: Sql.Ordered db row out) (of: FieldOf row k): Prop = {
  tells: ∀ (first second: row) => ordered.rank first = ordered.rank second → of.get first = of.get second
}

--| By the only column.
instance Sql.Ordered.decTellsOrdered [query: Sql.Query db row] [order: Sql.Order row] [of: FieldOf row k]
    [auto tells: Sql.Order.Tells row k order of]:
    Decidable (Sql.Ordered.Tells db row row k (query.ordered order) of) :=
  {
    holds = True,
    sound = yes => { tells = first second same => tells.tells first second (List.consInjectiveHead same) },
    complete = given => byComputing
  }

--| By an earlier column.
instance Sql.Ordered.decTellsEarlier [ordered: Sql.Ordered db row out] [order: Sql.Order row] [of: FieldOf row k]
    [auto before: Sql.Ordered.Tells db row out k ordered of]:
    Decidable (Sql.Ordered.Tells db row out k (ordered.thenBy order) of) :=
  {
    holds = True,
    sound = yes => { tells = first second same => before.tells first second (List.snocInjective _ _ _ _ same).left },
    complete = given => byComputing
  }

--| By the last column.
instance Sql.Ordered.decTellsLast [ordered: Sql.Ordered db row out] [order: Sql.Order row] [of: FieldOf row k]
    [auto tells: Sql.Order.Tells row k order of]:
    Decidable (Sql.Ordered.Tells db row out k (ordered.thenBy order) of) :=
  {
    holds = True,
    sound = yes => { tells = first second same => tells.tells first second (List.snocInjective _ _ _ _ same).right },
    complete = given => byComputing
  }

--| Only some values of each.
instance Sql.Ordered.decTellsSelect [ordered: Sql.Ordered db row any] [choice: Sql.Choice row out] [of: FieldOf row k]
    [auto before: Sql.Ordered.Tells db row any k ordered of]:
    Decidable (Sql.Ordered.Tells db row out k (ordered.select choice) of) :=
  { holds = True, sound = yes => { tells = before.tells }, complete = given => byComputing }

--| The rows of a table have each their own key. `isKey` and `present`, that the
--| column is the table's key and never holds a null, are `byComputing` and
--| `_ => byComputing` for a table written out.
theorem Sql.Table.keysApart ∀ [auto stored: Sql.Stored k] [state: db] (table: Sql.Table db row)
    (of: FieldOf row k) (keyed: table.Keyed state)
    (isKey: table.key = Sql.unique of)
    (present: ∀ (r: row) => ((Sql.unique of).values r).any .isNull = False):
    List.Distinct ((table.rows state).map of.get) :=
  let kept: (Sql.unique of).kept (table.rows state) = True := match key: table.key.kept (table.rows state) with
    | True => rewrite <- isKey then key
  Sql.Unique.keysApart of (table.rows state) kept present

--| [`Sql.Table.keysApart`] of a list of rows.
theorem Sql.Unique.keysApart ∀ [auto stored: Sql.Stored k] (of: FieldOf row k) (rows: List row)
    (kept: (Sql.unique of).kept rows = True)
    (present: ∀ (r: row) => ((Sql.unique of).values r).any .isNull = False):
    List.Distinct (rows.map of.get) :=
  match rows with
    | [] => Trivial
    | [first, ..rest] =>
      match noClash: rest.any ((Sql.unique of).clash first), keptRest: (Sql.unique of).kept rest with
        | False, True =>
          let apart := (List.anyReadsFalse rest ((Sql.unique of).clash first)).forward noClash
          Both
            (among =>
              let Witness other (Both member same) := List.memMapElim of.get (of.get first) rest among
              let sameValues := Eq.cong (x => [stored.write x]) same.flipped
              let clash := (Sql.unique of).clashOfSame first other (present first) sameValues
              Bool.falseNotTrue (rewrite <- apart other member then clash))
            (Sql.Unique.keysApart of rest keptRest present)

--| **An order that ends in the table's key leaves no two rows level**, whatever
--| filters its query has: what [`Sql.Ordered.pagesAreAll`] and
--| [`Sql.Ordered.wholeIs`] ask for as `apart`. The rows are those of one table
--| that is [`Sql.Table.Keyed`], as a rule on the model says of it:
--|
--|     Jobs.table.noneLevel .id keyed ask.jobs byComputing (_ => byComputing)
--|
--| `isKey` and `present`, that the column is the table's key and never holds a
--| null, are proved so for a table written out. That the order has the key in
--| it, and that the query is of the table, is found by computing, through
--| `.where` and its like, `.whereGiven`, `.whereAny`, `.ordered`, `.thenBy` and
--| `.select`. A join's rows, or groups, aren't covered: give `apart` by
--| [`Sql.Ordered.apartByKey`].
theorem Sql.Table.noneLevel ∀ [auto stored: Sql.Stored k] [state: db] (table: Sql.Table db row) (of: FieldOf row k)
    (keyed: table.Keyed state) (ordered: Sql.Ordered db row out)
    (isKey: table.key = Sql.unique of)
    (present: ∀ (r: row) => ((Sql.unique of).values r).any .isNull = False)
    [auto narrows: Sql.Ordered.Narrows db row out table ordered]
    [auto ends: Sql.Ordered.Tells db row out k ordered of]:
    List.Distinct ((ordered.rows state).map ordered.rank) :=
  let Witness keep same := narrows.kept state
  let keys := List.distinctMapFilter (table.rows state) of.get keep (table.keysApart of keyed isKey present)
  ordered.apartByKey of.get (ordered.rows state) ends.tells (rewrite same then keys)

--| **The pages one after another are the whole list, each row once and in its
--| order**, whatever the size of a page, for a list that ends its order in the
--| table's key ([`Sql.Ordered.pagesAreAll`], which has the details, with what it
--| asks for of the order found by computing):
--|
--|     -- … the program's own `Ask`, `Shop` and `Jobs`
--|     theorem listed ∀ (ask: Ask) (state: Shop) (size: Nat) (some: 0 < size) (keyed: Jobs.table.Keyed state):
--|         (ask.jobs.pages state size (ask.jobs.rows state).length).concat = ask.jobs.run state :=
--|       Jobs.table.pagesAreAll .id keyed ask.jobs byComputing (_ => byComputing) byComputing some (Nat.leRefl _)
--|
--| `unlimited` is `byComputing` for an order with no `.limit`: the pages bring
--| their own. `isKey` and `present` are as in [`Sql.Table.noneLevel`], which says
--| what the query may be.
theorem Sql.Table.pagesAreAll ∀ [auto eq: DecEq row] [auto stored: Sql.Stored k] [state: db] [size most: Nat]
    (table: Sql.Table db row) (of: FieldOf row k) (keyed: table.Keyed state) (ordered: Sql.Ordered db row out)
    (isKey: table.key = Sql.unique of)
    (present: ∀ (r: row) => ((Sql.unique of).values r).any .isNull = False)
    (unlimited: ordered.count = None)
    (some: 0 < size)
    (enough: (ordered.rows state).length ≤ most)
    [auto resumes: Sql.Ordered.Resumes db row out ordered]
    [auto narrows: Sql.Ordered.Narrows db row out table ordered]
    [auto ends: Sql.Ordered.Tells db row out k ordered of]:
    (ordered.pages state size most).concat = ordered.run state :=
  let apart := table.noneLevel of keyed ordered isKey present
  ordered.pagesAreAll resumes state size most unlimited some apart enough
