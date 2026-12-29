import Sql.Kind (TextKind)
import Sql.Piece (Raw)
import Sql.Value (Null, Words, Whole, Flag, Moment, Day)

-- The first row of each group in an order, with its laws.

--| Where a written value comes among those of its column: numbers, moments
--| and days smallest first, false before true, texts by code point, a null
--| last. It settles which of two rows comes first where the orders asked
--| for leave them level ([`Sql.Query.firstOfEach`]), and is not an order to
--| ask for: that is [`Sql.Ranked`]'s. The first number tells the kinds
--| apart, which one column never mixes, so that no two values have one
--| place ([`Sql.Value.placeTells`]).
def Sql.Value.place: (value: Sql.Value) → (Int, List Int)
  | Words text => (0, Sql.codePoints text)
  | Whole number => (1, [number])
  | Flag flag => (2, [if flag then 1 else 0])
  | Moment instant => (3, [instant.sinceEpoch])
  | Day date => (4, [date.days])
  | Null => (5, [])

--| A column's own order, by [`Sql.Value.place`] of what is written in it.
def Sql.Field.settling (field: Sql.Field row): Sql.Order row := {
  said = naming =>
    match field.kind with
      | TextKind => naming field.name ++ " collate \"C\""
      | _ => naming field.name,
  rank = r => (field.write r).place
}

--| A row's place in several orders, the first of them first.
def Sql.Order.places (orders: List (Sql.Order row)) (r: row): List (Int, List Int) := orders.map (order => order.rank r)

--| Whether `first` may come before `second` in the orders: at its place or
--| before it.
def Sql.Order.inOrder (orders: List (Sql.Order row)) (first second: row): Bool :=
  Ordering.isLessEq (Ord.compare (Sql.Order.places orders first) (Sql.Order.places orders second))

--| [`Sql.Order.inOrder`] as a statement about its orders, which a lemma can
--| read off it: from `inOrder [first, second] …` alone the compiler doesn't
--| tell what a lemma's `rest` is, the comparison having been computed.
type Sql.Order.Before (row: Type) (orders: List (Sql.Order row)) (first second: row): Prop = {
  holds: Sql.Order.inOrder orders first second = True
}

--| Of the rows with each value of a key, the one with the least place.
def Sql.Members.firsts [auto eq: DecEq k] (get: row → k) (place: row → List (Int, List Int)) (rows: List row):
    List row :=
  (Sql.Members.of get rows).filterMap (group => group.members.minBy place)

--| The orders and then every column of the query, which settles the rows
--| they leave level.
def Sql.Query.settled (query: Sql.Query db row) (orders: List (Sql.Order row)): List (Sql.Order row) :=
  orders ++ query.fields.map .settling

--| The first row of each group: of the rows with each value of `key`, the
--| one that comes first in the orders. The contact changed last in each team
--| is
--|
--|   Contacts.table.all |> .firstOfEach (Sql.the .team) [Sql.descending .changed]
--|
--| It is a query like any other: narrowed first, `.whereIs .shared True |>
--| .firstOfEach …`, it is the first of the rows that are left, and narrowed
--| after, those of the firsts that pass. It can be joined, counted, put in
--| order and fetched.
--|
--| A key no row has is not answered, and the rows whose key is null are one
--| group, as in [`Sql.From.groupBy`]. A null in an order comes last going up
--| and first going down: to pass over the rows with none, leave them out
--| first, `.where .changed Sql.notNull`.
--|
--| Rows the orders leave level, two contacts changed in the same moment,
--| have one answer too, the same on the model as on a database: they are
--| settled by the row's columns, one after another as the record has them,
--| each smallest first and a text by code point. So only rows equal in every
--| column are left. To choose which it is, say it: `[Sql.descending
--| .changed, Sql.descending .id]`.
--|
--| It is sent as PostgreSQL's `select distinct on`. The laws are
--| [`Sql.Query.firstOfEachSound`], that the row is one of the group's and
--| none comes before it, and [`Sql.Query.firstOfEachIs`], that there is one
--| for each group.
def Sql.Query.firstOfEach [auto eq: DecEq k] (query: Sql.Query db row)
    (key: Sql.Expr row k) (orders: List (Sql.Order row)):
    Sql.Query db row :=
  let all := query.settled orders
  let head := "(select distinct on (${key.text}) ${(query.columns.map Sql.name).joinWith ", "} from "
  let by := ") as ${Sql.name query.table}"
  { query |
    source = Some
      ([Raw head, ..query.chosenFrom]
        ++ query.filter
        ++ [Raw " order by ${[key.text, ..all.map .text].joinWith ", "}${by}"]),
    conditions = [],
    tests = state => [],
    rows = state => Sql.Members.firsts key.column.get (Sql.Order.places all) (query.rows state)
  }

--| Of groups that split the rows, the first of the rows with any one key is
--| the least of those rows, and there is none where no row has the key.
--| By induction on the groups: either the key is the first group's, whose
--| rows are all those with it and leave no other group any, or its rows are
--| among those the first group left.
theorem Sql.Members.splitsFirsts ∀ [auto eq: DecEq k] (get: row → k) (place: row → List (Int, List Int))
    (groups: List (Sql.Members k row)) (rows: List row)
    (splits: Sql.Members.Splits get groups rows) (key: k):
    (groups.filterMap (group => group.members.minBy place)).filter (r => get r == key)
      = ((rows.filter (r => get r == key)).minBy place).toList :=
  match groups with
    | [] =>
      let none: rows = [] := splits
      rewrite none
    | [first, ..rest] =>
      let (some, all, later) := splits
      let left := rows.filter (r => !(get r == first.key))
      let below := Sql.Members.splitsFirsts get place rest left later key
      match least: first.members.minBy place with
        | None =>
          let empty: first.members = [] := List.minByNone first.members place least
          (Bool.trueNotFalse (rewrite empty at some then some)).impossible
        | Some r =>
          let member: r ∈ first.members := (List.minBySome first.members place r least).left
          let own: (get r == first.key) = True :=
            (List.memFilter rows (r => get r == first.key) (rewrite all at member then member)).right
          match same: first.key == key with
            | True =>
              let is: first.key = key := DecEq.sound same
              let none: left.filter (r => get r == key) = [] := List.filterNone _ _ (r inLeft =>
                rewrite <- is then Bool.notTrue _ (List.memFilter rows (r => !(get r == first.key)) inLeft).right)
              let these: rows.filter (r => get r == key) = first.members := rewrite <- is then all.flipped
              rewrite none at below then (rewrite these, least, <- is, own, is, below)
            | False =>
              let other: (get r == key) = False := rewrite DecEq.sound own then same
              let untouched: left.filter (r => get r == key) = rows.filter (r => get r == key) :=
                List.filterFilterWithin _ _ rows (r isIt =>
                  match also: get r == first.key with
                    | False => byComputing
                    | True => (Bool.trueNotFalse (rewrite <- DecEq.sound also, isIt at same then same)).impossible)
              rewrite untouched at below then (rewrite other, below)

--| There is one first row for each key a row has, and none for any other: the
--| firsts with a key are the least of the rows with it, in the orders and
--| then by the columns.
theorem Sql.Query.firstOfEachIs ∀ [auto eq: DecEq k] (query: Sql.Query db row) (key: Sql.Expr row k)
    (orders: List (Sql.Order row)) (state: db) (value: k):
    ((query.firstOfEach key orders).rows state).filter (r => key.column.get r == value)
      = (((query.rows state).filter (r => key.column.get r == value)).minBy
        (Sql.Order.places (query.settled orders))).toList :=
  Sql.Members.splitsFirsts key.column.get
    (Sql.Order.places (query.settled orders))
    (Sql.Members.of key.column.get (query.rows state))
    (query.rows state)
    (Sql.Members.ofSplits key.column.get (query.rows state))
    value

--| The orders are followed before the columns are looked at: a row that may
--| come before another by the orders and then more, may by the orders.
theorem Sql.Order.inOrderFirst ∀ (orders more: List (Sql.Order row)) (first second: row)
    (all: Sql.Order.inOrder (orders ++ more) first second = True):
    Sql.Order.inOrder orders first second = True :=
  match orders with
    | [] => byComputing
    | [order, ..rest] =>
      match Ord.compare (order.rank first) (order.rank second), all with
        | Less, _ => byComputing
        | Equal, all => Sql.Order.inOrderFirst rest more first second all

--| A first row is one of the query's, and no row of its group comes before
--| it in the orders.
theorem Sql.Query.firstOfEachSound ∀ [auto eq: DecEq k] (query: Sql.Query db row) (key: Sql.Expr row k)
    (orders: List (Sql.Order row)) (state: db) (r: row)
    (found: r ∈ (query.firstOfEach key orders).rows state):
    r ∈ query.rows state
      ∧ ∀ (other ∈ query.rows state) => key.column.get other = key.column.get r → Sql.Order.Before _ orders r other :=
  let all := query.settled orders
  let rows := query.rows state
  match (List.memFilterMap _ _ _).forward found with
    | (group, inGroups, least) =>
      let these := Sql.Members.areAll key.column.get rows group inGroups
      let (member, atMost) := List.minBySome group.members (Sql.Order.places all) r least
      let (inRows, own) :=
        List.memFilter rows (r => key.column.get r == group.key) (rewrite these at member then member)
      (
        inRows,
        other inOthers same =>
          let its: (key.column.get other == group.key) = True := rewrite same then own
          let there: other ∈ group.members :=
            rewrite these then List.memFilterIntro rows (r => key.column.get r == group.key) inOthers its
          let places := Sql.Order.places all
          let before: Sql.Order.inOrder all r other = True := match step: Ord.compare (places r) (places other) with
            | Greater => (Ord.lessEqTo (places r) (places other) (atMost other there) step).impossible
            | Less | Equal => byComputing
          { holds = Sql.Order.inOrderFirst orders (query.fields.map .settling) r other before }
      )

--| Two values with one place are one value.
theorem Sql.Value.placeTells ∀ (first second: Sql.Value) (same: first.place = second.place): first = second :=
  match first, second with
    | Words x, Words y =>
      let level: List.compareLex Int.compare (Sql.codePoints x) (Sql.codePoints y) = Equal :=
        rewrite Eq.cong .snd same then Ord.compareSelf (Sql.codePoints y)
      let compared: Text.compareChars x.toList y.toList = Equal :=
        rewrite <- Sql.codePointsCompare x.toList y.toList then level
      Eq.cong Words (Ord.equal x y compared)
    | Whole x, Whole y => Eq.cong Whole (List.consInjectiveHead (Eq.cong .snd same))
    | Flag True, Flag True => byComputing
    | Flag False, Flag False => byComputing
    | Moment x, Moment y =>
      Eq.cong (number => Moment { sinceEpoch = number }) (List.consInjectiveHead (Eq.cong .snd same))
    | Day x, Day y => Eq.cong (number => Day { days = number }) (List.consInjectiveHead (Eq.cong .snd same))
    | Null, Null => byComputing

--| Two rows at one place in several orders are at one place in each.
theorem Sql.Order.placesSame ∀ (orders: List (Sql.Order row)) (first second: row)
    (level: Sql.Order.places orders first = Sql.Order.places orders second):
    ∀ (order ∈ orders) => order.rank first = order.rank second :=
  match orders with
    | [] => order none => none.impossible
    | [one, ..rest] => order member =>
      match member with
        | Inl is => rewrite <- is then List.consInjectiveHead level
        | Inr inRest => Sql.Order.placesSame rest first second (Eq.cong (.drop 1) level) order inRest

--| Which row is first is settled: two rows that neither the orders nor the
--| columns tell apart have the same value in every column, so an answer can't
--| tell them apart either.
theorem Sql.Query.settledTells ∀ (query: Sql.Query db row) (orders: List (Sql.Order row)) (first second: row)
    (level: Sql.Order.places (query.settled orders) first = Sql.Order.places (query.settled orders) second):
    ∀ (field ∈ query.fields) => field.write first = field.write second :=
  field member =>
    let inAll: field.settling ∈ query.settled orders :=
      List.memAppendRight field.settling orders
        (query.fields.map .settling)
        (List.memMap query.fields field member .settling)
    Sql.Value.placeTells
      (field.write first)
      (field.write second)
      (Sql.Order.placesSame (query.settled orders) first second level field.settling inAll)

test "Sql: the first row of each group, in an order and then by the columns" :=
  let first := (orders: List (Sql.Order Sql.Example.Pair)) =>
    Sql.Example.table.all.firstOfEach (Sql.the Sql.Example.b) orders
  let rows :=
    [{ a = 4, b = Some 1 }, { a = 1, b = None }, { a = 5, b = None }, { a = 2, b = Some 1 }, { a = 3, b = Some 9 }]
  let greatest := first [Sql.descending Sql.Example.a]
  (greatest.run rows).sortOn .a == [{ a = 3, b = Some 9 }, { a = 4, b = Some 1 }, { a = 5, b = None }]
    ∧ ((first []).run rows).sortOn .a == [{ a = 1, b = None }, { a = 2, b = Some 1 }, { a = 3, b = Some 9 }]
    ∧ greatest.run [] == []
    ∧ greatest.statement.text
      == "select \"a\", \"b\" from (select distinct on (\"b\") \"a\", \"b\" from \"pairs\" order by \"b\", \"a\" desc, \"a\", \"b\") as \"pairs\""

test "Sql: narrowed before is the first of what is left, and narrowed after is some of the firsts" :=
  let all := Sql.Example.table.all
  let first := (query: Sql.Query (List Sql.Example.Pair) Sql.Example.Pair) =>
    query.firstOfEach (Sql.the Sql.Example.b) [Sql.ascending Sql.Example.a]
  let before := first (all.where Sql.Example.a (Sql.atLeast 2))
  let after := (first all).where Sql.Example.a (Sql.atLeast 2)
  let rows := [{ a = 1, b = Some 1 }, { a = 2, b = Some 1 }, { a = 3, b = Some 9 }]
  (before.run rows).map .a == [3, 2]
    ∧ (after.run rows).map .a == [3]
    ∧ before.statement
      == {
        text = "select \"a\", \"b\" from (select distinct on (\"b\") \"a\", \"b\" from \"pairs\" where \"a\" >= $1 order by \"b\", \"a\", \"a\", \"b\") as \"pairs\"",
        values = [Whole 2]
      }
    ∧ after.statement
      == {
        text = "select \"a\", \"b\" from (select distinct on (\"b\") \"a\", \"b\" from \"pairs\" order by \"b\", \"a\", \"a\", \"b\") as \"pairs\" where \"a\" >= $1",
        values = [Whole 2]
      }

test "Sql: a text settles a tie by code point" :=
  let named: Sql.Field (Nat, Text) :=
    { name = "name", kind = TextKind, nullable = False, write = row => Words row.snd, unheld = _ => None }
  named.settling.text == "\"name\" collate \"C\""
    ∧ [(1, "a"), (2, "Z"), (3, "É")].sortOn named.settling.rank |> .map .fst == [2, 1, 3]

--| What an order going down says of the row it puts first: no other row's
--| value is greater. `number` is the number a value is ordered by, as
--| `ranks` shows by computing:
--|
--|   let (inTable, before) :=
--|     Contacts.table.all.firstOfEachSound key [Sql.descending .changed, Sql.descending .id] db shown found
--|   Sql.descendingFirst shown other .changed .sinceEpoch (_ => byComputing) (before other inTable sameTeam)
--|
--| says `other.changed.sinceEpoch ≤ shown.changed.sinceEpoch`.
theorem Sql.descendingFirst ∀ [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] [rest: List (Sql.Order row)]
    (first other: row) (of: FieldOf row a) (number: a → Int)
    (ranks: ∀ (value: a) => ranked.rank value = (0, [number value]))
    (before: Sql.Order.Before _ [Sql.descending of, ..rest] first other):
    number (of.get other) ≤ number (of.get first) :=
  let head := Sql.Order.inOrderFirst [Sql.descending of] rest first other before.holds
  match step: Int.compare (0 - number (of.get first)) (0 - number (of.get other)) with
    | Greater =>
      rewrite ranks (of.get first), ranks (of.get other), step at head then (Bool.falseNotTrue head).impossible
    | Less => arithmetic [Ord.lessThanOf (0 - number (of.get first)) (0 - number (of.get other)) step]
    | Equal => arithmetic [Ord.equal (0 - number (of.get first)) (0 - number (of.get other)) step]

--| What an order going up says of the row it puts first: no other row's
--| value is less. See [`Sql.descendingFirst`].
theorem Sql.ascendingFirst ∀ [auto stored: Sql.Stored a] [auto ranked: Sql.Ranked a] [rest: List (Sql.Order row)]
    (first other: row) (of: FieldOf row a) (number: a → Int)
    (ranks: ∀ (value: a) => ranked.rank value = (0, [number value]))
    (before: Sql.Order.Before _ [Sql.ascending of, ..rest] first other):
    number (of.get first) ≤ number (of.get other) :=
  let head := Sql.Order.inOrderFirst [Sql.ascending of] rest first other before.holds
  match step: Int.compare (number (of.get first)) (number (of.get other)) with
    | Greater =>
      rewrite ranks (of.get first), ranks (of.get other), step at head then (Bool.falseNotTrue head).impossible
    | Less => arithmetic [Ord.lessThanOf (number (of.get first)) (number (of.get other)) step]
    | Equal => arithmetic [Ord.equal (number (of.get first)) (number (of.get other)) step]
