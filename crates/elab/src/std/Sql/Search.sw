import Sql.Piece (Raw, Hole)
import Sql.Value (Words)

--| More tests of a column's value ([`Sql.Test`]), put on a field as `Sql.is`
--| is: the text contains or starts with this, the same ignoring case, and the
--| value is one of these.
--|
--|   import Std (Sql, Text)
--|
--|   @[sql]
--|   type Person = { id: Nat, name: Text }
--|
--|   @[sql]
--|   type Phone = { id: Nat, person: Nat, number: Text }
--|
--|   type Book = { people: List Person, phones: List Phone }
--|
--|   def People.table: Sql.Table Book Person := Sql.table .people (key := .id)
--|
--|   def Phones.table: Sql.Table Book Phone := Sql.table .phones (key := .id)
--|
--|   def named (part: Text): Sql.Query Book Person := People.table.all |> .where .name (Sql.containsIgnoringCase part)
--|
--|   def phonesOf (people: List Person): Sql.Query Book Phone :=
--|     Phones.table.all |> .where .person (Sql.isIn (people.map .id))
--|
--|   def book: Book := {
--|     people = [{ id = 1, name = "José Ñandú" }, { id = 2, name = "Ada" }],
--|     phones = [{ id = 1, person = 1, number = "555" }, { id = 2, person = 2, number = "777" }]
--|   }
--|
--|   test "found however it is typed, with the phones of those found" :=
--|     let found := (named "JOSÉ").run book
--|     found.map .id == [1] ∧ ((phonesOf found).run book).map .number == ["555"]
--|
--| **Text.** What is looked for is itself, character for character: `%`, `_`
--| and `\` mean nothing special, every text contains and starts with the empty
--| text, and an `é` of one character is not the `é` of two (an `e` and a
--| combining accent). It is the same whatever the database's or the column's
--| collation: the search is sent with `collate "C"`, which compares bytes.
--| `Sql.isIn` compares as `Sql.is` does.
--|
--| **Ignoring case** is [`Text.foldCase`] of both sides: in any script, and one
--| character for one character. What a database's own `lower` and `ilike` do
--| depends on the collation, and on the version of PostgreSQL or of the
--| operating system, so the model could not say it. Instead the statement
--| itself says which letters to change to which, only those of the text
--| looked for: `translate("name" collate "C", 'JOSſÉ', 'jossé')`, as values.
--|
--| **Speed.** A test that contains, or that ignores case, reads every row that
--| the other tests leave: 50,000 short names took 14 ms on a laptop.
--| `Sql.startsWith` can use an index whose collation is `"C"`. So for a large
--| table searched by how a name starts, ignoring case, store the folded text
--| in a column of its own, declared `text collate "C"`, with an index, and ask
--| `Sql.startsWith part.foldCase` of it.
-- What PostgreSQL promises: strpos, starts_with and translate in
-- https://www.postgresql.org/docs/18/functions-string.html, the C collation in
-- https://www.postgresql.org/docs/18/collation.html, `= any` in
-- https://www.postgresql.org/docs/18/functions-comparisons.html and an array's
-- text in https://www.postgresql.org/docs/18/arrays.html. strpos compares bytes
-- under C, and in UTF-8 no character's bytes start inside another's.

--| A text's test: `sent` is the SQL of it, given the subject, and `passes` what
--| it means. Null is unknown. A `part` with U+0000 is in no column, so nothing
--| passes, and it is not sent ([`Sql.Test.settled`]).
def Sql.wording [auto worded: Sql.Worded a] (part: Text) (sent: (subject: Text) → List Sql.Piece) (passes: Text → Bool):
    Sql.Test a :=
  {
    pieces = subject => if Sql.fitsText part then sent subject else Sql.Test.settled subject False,
    truth = value => (worded.words value).map passes
  }

--| The text contains `part`: `.where .name (Sql.contains "ada")`. Every text
--| contains the empty text. Unknown when the column is null. To ignore case,
--| [`Sql.containsIgnoringCase`].
def Sql.contains [auto worded: Sql.Worded a] (part: Text): Sql.Test a :=
  Sql.wording part
    (subject => [Raw "strpos(${subject} collate \"C\", ", Hole (Words part), Raw ") > 0"])
    (.contains part)

--| The text starts with `part`. Every text starts with the empty text. Unknown
--| when the column is null.
def Sql.startsWith [auto worded: Sql.Worded a] (part: Text): Sql.Test a :=
  Sql.wording part
    (subject => [Raw "starts_with(${subject} collate \"C\", ", Hole (Words part), Raw ")"])
    (.startsWith part)

--| The letters to change before a comparison with `folded`, a folded text, each
--| with what it is changed to: those that fold to a character of `folded`.
def Sql.Folding.letters (folded: Text): List (Char, Char) :=
  [for char in folded.toList.unique, other in char.unfoldCase => (other, char)]

--| The subject with its letters folded as far as a comparison with `folded`,
--| a folded text, can tell ([`Sql.Folding.letters`]). Any other character is
--| left, and is none of `folded`'s either way, since a character of `folded` is
--| itself folded. So the comparison comes out as with the whole text folded:
--| [`Sql.foldedForContains`], [`Sql.foldedForStartsWith`] and
--| [`Sql.foldedForIs`].
def Sql.foldedFor (folded subject: Text): List Sql.Piece :=
  let changes := Sql.Folding.letters folded
  if changes.isEmpty then [Raw "${subject} collate \"C\""]
  else
    [
      Raw "translate(${subject} collate \"C\", ",
      Hole (Words (Text.fromList (changes.map .fst))),
      Raw ", ",
      Hole (Words (Text.fromList (changes.map .snd))),
      Raw ")"
    ]

--| The text contains `part`, ignoring case: `JOSÉ` is in `José Ñandú`. The
--| two are compared by [`Text.foldCase`], whose doc says what it folds.
--| Unknown when the column is null.
def Sql.containsIgnoringCase [auto worded: Sql.Worded a] (part: Text): Sql.Test a :=
  Sql.wording part
    (subject =>
      [Raw "strpos(", ..Sql.foldedFor part.foldCase subject] ++ [Raw ", ", Hole (Words part.foldCase), Raw ") > 0"])
    (.foldCase.contains part.foldCase)

--| The text starts with `part`, ignoring case, as [`Sql.containsIgnoringCase`]
--| does.
def Sql.startsWithIgnoringCase [auto worded: Sql.Worded a] (part: Text): Sql.Test a :=
  Sql.wording part
    (subject =>
      [Raw "starts_with(", ..Sql.foldedFor part.foldCase subject] ++ [Raw ", ", Hole (Words part.foldCase), Raw ")"])
    (.foldCase.startsWith part.foldCase)

--| The text is `x`, ignoring case, as [`Sql.containsIgnoringCase`] does: for an
--| e-mail address or a user's name. It doesn't stop two rows that differ
--| only in case: for that, store the folded text and make its column unique.
def Sql.isIgnoringCase [auto worded: Sql.Worded a] (x: Text): Sql.Test a :=
  Sql.wording x
    (subject => Sql.foldedFor x.foldCase subject ++ [Raw " = ", Hole (Words x.foldCase)])
    (.foldCase == x.foldCase)

--| Texts as the text of a PostgreSQL array. Each is in double quotes, with a
--| backslash before a quote or a backslash inside, so that none can end its own
--| quoting, and a text `NULL` is not a null.
def Sql.arrayText (texts: List Text): Text :=
  let quoted := (text: Text) => "\"" ++ (text.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""
  "{" ++ (texts.map quoted).joinWith "," ++ "}"

--| One of `xs`: `.where .person (Sql.isIn (people.map .id))` is the rows that
--| belong to any of the people. With an empty `xs` no row passes, and every row
--| passes the test's `.not`.
--|
--| It means what [`Sql.is`] of each, joined by "or", means. So a null in the
--| column is not one of any values, nor is it when `None` is in `xs`; and with
--| a `None` in `xs` no row passes the `.not`, as SQL has it. An `x` that no
--| column can hold equals nothing there, and is not sent.
--|
--| However many the values are, they are sent as one, an array.
def Sql.isIn [auto stored: Sql.Stored a] [auto eq: DecEq a] (xs: List a): Sql.Test a := {
  pieces = subject =>
    -- A null isn't put in the array, where a session's `array_nulls` could make a text of it.
    let hasNull := xs.any (x => (stored.write x).isNull)
    let held := xs.filter stored.fits |> .filterMap (x => (stored.write x).sent)
    if held.isEmpty ∧ !hasNull ∧ !xs.isEmpty then Sql.Test.settled subject False
    else
      let one := [Raw "${subject} = any(", Hole (Words (Sql.arrayText held)), Raw "::${stored.kind.name}[])"]
      if hasNull then [Raw "(", ..one] ++ [Raw " or null)"] else one,
  truth = y => xs.foldRight (Some False) (x others => Sql.or3 ((Sql.is x).truth y) others)
}

-- What each keeps

--| A row passes `(Sql.contains part).on field` exactly when the column's text
--| contains `part`.
theorem Sql.containsHolds ∀ (of: FieldOf row Text) (part: Text) (r: row):
    ((Sql.contains part).on of).holds r = (of.get r).contains part :=
  cases

--| A row passes the opposite exactly when the column's text doesn't contain
--| `part`.
theorem Sql.notContainsHolds ∀ (of: FieldOf row Text) (part: Text) (r: row):
    ((Sql.contains part).on of).not.holds r = !((of.get r).contains part) :=
  cases

--| A row passes `(Sql.startsWith part).on field` exactly when the column's text
--| starts with `part`.
theorem Sql.startsWithHolds ∀ (of: FieldOf row Text) (part: Text) (r: row):
    ((Sql.startsWith part).on of).holds r = (of.get r).startsWith part :=
  cases

--| A row passes the opposite exactly when the column's text doesn't start with
--| `part`.
theorem Sql.notStartsWithHolds ∀ (of: FieldOf row Text) (part: Text) (r: row):
    ((Sql.startsWith part).on of).not.holds r = !((of.get r).startsWith part) :=
  cases

--| A row passes `(Sql.containsIgnoringCase part).on field` exactly when the
--| column's text folded contains `part` folded.
theorem Sql.containsIgnoringCaseHolds ∀ (of: FieldOf row Text) (part: Text) (r: row):
    ((Sql.containsIgnoringCase part).on of).holds r = (of.get r).foldCase.contains part.foldCase :=
  cases

--| A row passes the opposite exactly when it doesn't.
theorem Sql.notContainsIgnoringCaseHolds ∀ (of: FieldOf row Text) (part: Text) (r: row):
    ((Sql.containsIgnoringCase part).on of).not.holds r = !((of.get r).foldCase.contains part.foldCase) :=
  cases

--| A row passes `(Sql.startsWithIgnoringCase part).on field` exactly when the
--| column's text folded starts with `part` folded.
theorem Sql.startsWithIgnoringCaseHolds ∀ (of: FieldOf row Text) (part: Text) (r: row):
    ((Sql.startsWithIgnoringCase part).on of).holds r = (of.get r).foldCase.startsWith part.foldCase :=
  cases

--| A row passes the opposite exactly when it doesn't.
theorem Sql.notStartsWithIgnoringCaseHolds ∀ (of: FieldOf row Text) (part: Text) (r: row):
    ((Sql.startsWithIgnoringCase part).on of).not.holds r = !((of.get r).foldCase.startsWith part.foldCase) :=
  cases

--| A row passes `(Sql.isIgnoringCase x).on field` exactly when the column's
--| text and `x` fold to one text.
theorem Sql.isIgnoringCaseHolds ∀ (of: FieldOf row Text) (x: Text) (r: row):
    ((Sql.isIgnoringCase x).on of).holds r = ((of.get r).foldCase == x.foldCase) :=
  cases

--| A row passes the opposite exactly when they don't.
theorem Sql.notIsIgnoringCaseHolds ∀ (of: FieldOf row Text) (x: Text) (r: row):
    ((Sql.isIgnoringCase x).on of).not.holds r = !((of.get r).foldCase == x.foldCase) :=
  cases

--| A row passes `(Sql.contains part).on field`, for a column that may be
--| null, exactly when the column has a text and it contains `part`.
theorem Sql.containsHoldsOption ∀ (of: FieldOf row (Option Text)) (part: Text) (r: row):
    ((Sql.contains part).on of).holds r = (of.get r).any (.contains part) :=
  match of.get r with
    | Some text => cases
    | None => byComputing

--| A row passes `(Sql.startsWith part).on field`, for a column that may be
--| null, exactly when the column has a text and it starts with `part`.
theorem Sql.startsWithHoldsOption ∀ (of: FieldOf row (Option Text)) (part: Text) (r: row):
    ((Sql.startsWith part).on of).holds r = (of.get r).any (.startsWith part) :=
  match of.get r with
    | Some text => cases
    | None => byComputing

--| A row passes `(Sql.containsIgnoringCase part).on field`, for a column that may be
--| null, exactly when the column has a text and it, folded, contains `part` folded.
theorem Sql.containsIgnoringCaseHoldsOption ∀ (of: FieldOf row (Option Text)) (part: Text) (r: row):
    ((Sql.containsIgnoringCase part).on of).holds r = (of.get r).any (.foldCase.contains part.foldCase) :=
  match of.get r with
    | Some text => cases
    | None => byComputing

--| A row passes `(Sql.startsWithIgnoringCase part).on field`, for a column that may be
--| null, exactly when the column has a text and it, folded, starts with `part` folded.
theorem Sql.startsWithIgnoringCaseHoldsOption ∀ (of: FieldOf row (Option Text)) (part: Text) (r: row):
    ((Sql.startsWithIgnoringCase part).on of).holds r = (of.get r).any (.foldCase.startsWith part.foldCase) :=
  match of.get r with
    | Some text => cases
    | None => byComputing

--| A row passes `(Sql.isIgnoringCase x).on field`, for a column that may be
--| null, exactly when the column has a text and it and `x` fold to one text.
theorem Sql.isIgnoringCaseHoldsOption ∀ (of: FieldOf row (Option Text)) (x: Text) (r: row):
    ((Sql.isIgnoringCase x).on of).holds r = (of.get r).any ((text: Text) => text.foldCase == x.foldCase) :=
  match of.get r with
    | Some text => cases
    | None => byComputing

--| A row passes `(Sql.isIn xs).on field` exactly when it passes `Sql.is` of one
--| of `xs`.
theorem Sql.isInHolds ∀ [auto stored: Sql.Stored a] [auto eq: DecEq a] (of: FieldOf row a) (xs: List a) (r: row):
    ((Sql.isIn xs).on of).holds r = xs.any (x => ((Sql.is x).on of).holds r) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let later := Sql.isInHolds of rest r
      match one: (Sql.is x).truth (of.get r), others: (Sql.isIn rest).truth (of.get r) with
        | Some True, _ => byComputing
        | Some False, Some True => later
        | Some False, Some False => later
        | Some False, None => later
        | None, Some True => later
        | None, Some False => later
        | None, None => later

--| A row found by `Sql.isIn xs` has one of `xs` in its column.
theorem Sql.isInFound ∀ [auto stored: Sql.Stored a] [auto eq: DecEq a] [xs: List a] (of: FieldOf row a) (r: row)
    (found: ((Sql.isIn xs).on of).holds r = True):
    of.get r ∈ xs :=
  let some: xs.any (x => ((Sql.is x).on of).holds r) = True := Eq.trans (Sql.isInHolds of xs r).flipped found
  List.anyTrueElim xs (x => ((Sql.is x).on of).holds r) (of.get r ∈ xs) some (x member passes =>
    match (stored.write (of.get r)).isNull || (stored.write x).isNull, same: of.get r == x with
      | False, True => rewrite DecEq.sound same then member)

--| A row with one of `xs` in its column, not null, is found by `Sql.isIn xs`.
theorem Sql.isInFinds ∀ [auto stored: Sql.Stored a] [auto eq: DecEq a] [xs: List a] (of: FieldOf row a) (r: row)
    (member: of.get r ∈ xs)
    [auto present: (stored.write (of.get r)).isNull = False]:
    ((Sql.isIn xs).on of).holds r = True :=
  Eq.trans
    (Sql.isInHolds of xs r)
    (List.anyOfMem xs (x => ((Sql.is x).on of).holds r) (of.get r) (rewrite present, DecEq.refl (of.get r)) member)

test "Sql.contains and Sql.startsWith: what is sent" :=
  (Sql.contains "50%": Sql.Test Text).pieces "\"w\""
    == [Raw "strpos(\"w\" collate \"C\", ", Hole (Words "50%"), Raw ") > 0"]
    ∧ (Sql.startsWith "a_": Sql.Test Text).pieces "\"w\""
      == [Raw "starts_with(\"w\" collate \"C\", ", Hole (Words "a_"), Raw ")"]
    ∧ (Sql.contains "a\u{0}b": Sql.Test Text).pieces "\"w\"" == [Raw "\"w\" <> \"w\""]

test "Sql.containsIgnoringCase and its like: what is sent" :=
  (Sql.Statement.of ((Sql.containsIgnoringCase "Osé": Sql.Test Text).pieces "\"w\""))
    == {
      text = "strpos(translate(\"w\" collate \"C\", $1, $2), $3) > 0",
      values = [Words "OSſÉ", Words "ossé", Words "osé"]
    }
    ∧ (Sql.Statement.of ((Sql.startsWithIgnoringCase "É": Sql.Test Text).pieces "\"w\""))
      == {
        text = "starts_with(translate(\"w\" collate \"C\", $1, $2), $3)",
        values = [Words "É", Words "é", Words "é"]
      }
    ∧ (Sql.Statement.of ((Sql.isIgnoringCase "É": Sql.Test Text).pieces "\"w\""))
      == { text = "translate(\"w\" collate \"C\", $1, $2) = $3", values = [Words "É", Words "é", Words "é"] }
    ∧ (Sql.Statement.of ((Sql.containsIgnoringCase "007": Sql.Test Text).pieces "\"w\""))
      == { text = "strpos(\"w\" collate \"C\", $1) > 0", values = [Words "007"] }

test "a text's tests: what they mean, null included" :=
  let passes := (check: Sql.Test (Option Text)) => check.truth (Some "José 50%")
  passes (Sql.contains "é 5") == Some True
    ∧ passes (Sql.contains "") == Some True
    ∧ passes (Sql.contains "_") == Some False
    ∧ passes (Sql.contains "JOSÉ") == Some False
    ∧ passes (Sql.containsIgnoringCase "OSÉ") == Some True
    ∧ passes (Sql.startsWith "José") == Some True
    ∧ passes (Sql.startsWith "osé") == Some False
    ∧ passes (Sql.startsWithIgnoringCase "JOS") == Some True
    ∧ passes (Sql.isIgnoringCase "JOSÉ 50%") == Some True
    ∧ passes (Sql.isIgnoringCase "JOSE\u{301} 50%") == Some False
    ∧ (Sql.contains "": Sql.Test (Option Text)).truth None == None
    ∧ (Sql.containsIgnoringCase "").not.truth (None: Option Text) == None

test "Sql.isIn: what is sent" :=
  (Sql.isIn [1, 2]: Sql.Test Nat).pieces "\"w\""
    == [Raw "\"w\" = any(", Hole (Words "{\"1\",\"2\"}"), Raw "::bigint[])"]
    ∧ (Sql.isIn []: Sql.Test Nat).pieces "\"w\"" == [Raw "\"w\" = any(", Hole (Words "{}"), Raw "::bigint[])"]
    ∧ (Sql.isIn [Some "a\"b\\c,", None, Some "NULL"]: Sql.Test (Option Text)).pieces "\"w\""
      == [Raw "(", Raw "\"w\" = any(", Hole (Words "{\"a\\\"b\\\\c,\",\"NULL\"}"), Raw "::text[])", Raw " or null)"]
    ∧ (Sql.isIn [1, 9223372036854775808]: Sql.Test Nat).pieces "\"w\""
      == [Raw "\"w\" = any(", Hole (Words "{\"1\"}"), Raw "::bigint[])"]
    ∧ (Sql.isIn [9223372036854775808]: Sql.Test Nat).pieces "\"w\"" == [Raw "\"w\" <> \"w\""]

test "Sql.isIn: what it means, none and null included" :=
  let truth := (xs: List (Option Nat)) (y: Option Nat) => (Sql.isIn xs).truth y
  truth [Some 1, Some 2] (Some 2) == Some True
    ∧ truth [Some 1, Some 2] (Some 3) == Some False
    ∧ truth [Some 1, None] (Some 1) == Some True
    ∧ truth [Some 1, None] (Some 3) == None
    ∧ truth [Some 1] None == None
    ∧ truth [] (Some 1) == Some False
    ∧ truth [] None == Some False
