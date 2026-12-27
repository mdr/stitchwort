-- What each comparison with a value keeps, for each type a column that is
-- never null can have: `is`, `atLeast`, `atMost`, `lessThan` and `moreThan`,
-- and the opposite of each. Those of a `Nat` that are older are in
-- Sql/Laws.sw, those of a moment in Sql/JoinLaws.sw. A column that may be
-- null passes neither a comparison nor its opposite where it is null
-- ([`Sql.Condition.notSound`] is what still holds of it).

--| A row passes `((Sql.is x).on field).not`, for a column of numbers,
--| exactly when the column is not `x` there.
theorem Sql.notIsHoldsNat ∀ (of: FieldOf row Nat) (x: Nat) (r: row):
    ((Sql.is x).on of).not.holds r = !(of.get r == x) :=
  cases

--| A row passes `(Sql.lessThan x).on field`, for a column of numbers,
--| exactly when the column is less than `x` there.
theorem Sql.lessThanHoldsNat ∀ (of: FieldOf row Nat) (x: Nat) (r: row):
    ((Sql.lessThan x).on of).holds r = (of.get r < x) :=
  cases

--| A row passes `((Sql.lessThan x).on field).not`, for a column of numbers,
--| exactly when the column is `x` or more there.
theorem Sql.notLessThanHoldsNat ∀ (of: FieldOf row Nat) (x: Nat) (r: row):
    ((Sql.lessThan x).on of).not.holds r = (x ≤ of.get r) :=
  cases

--| A row passes `(Sql.moreThan x).on field`, for a column of numbers,
--| exactly when the column is more than `x` there.
theorem Sql.moreThanHoldsNat ∀ (of: FieldOf row Nat) (x: Nat) (r: row):
    ((Sql.moreThan x).on of).holds r = (x < of.get r) :=
  cases

--| A row passes `((Sql.moreThan x).on field).not`, for a column of numbers,
--| exactly when the column is `x` or less there.
theorem Sql.notMoreThanHoldsNat ∀ (of: FieldOf row Nat) (x: Nat) (r: row):
    ((Sql.moreThan x).on of).not.holds r = (of.get r ≤ x) :=
  cases

--| A row passes `(Sql.is x).on field`, for a column of `Int`, exactly when
--| the column is `x` there.
theorem Sql.isHoldsInt ∀ (of: FieldOf row Int) (x: Int) (r: row): ((Sql.is x).on of).holds r = (of.get r == x) := cases

--| A row passes the opposite exactly when the column is not `x`.
theorem Sql.notIsHoldsInt ∀ (of: FieldOf row Int) (x: Int) (r: row):
    ((Sql.is x).on of).not.holds r = !(of.get r == x) :=
  cases

--| A row passes `(Sql.atLeast x).on field` exactly when the column is `x`
--| or more.
theorem Sql.atLeastHoldsInt ∀ (of: FieldOf row Int) (x: Int) (r: row):
    ((Sql.atLeast x).on of).holds r = (x ≤ of.get r) :=
  cases

--| A row passes the opposite exactly when the column is less than `x`.
theorem Sql.notAtLeastHoldsInt ∀ (of: FieldOf row Int) (x: Int) (r: row):
    ((Sql.atLeast x).on of).not.holds r = (of.get r < x) :=
  cases

--| A row passes `(Sql.atMost x).on field` exactly when the column is `x` or
--| less.
theorem Sql.atMostHoldsInt ∀ (of: FieldOf row Int) (x: Int) (r: row): ((Sql.atMost x).on of).holds r = (of.get r ≤ x) :=
  cases

--| A row passes the opposite exactly when the column is more than `x`.
theorem Sql.notAtMostHoldsInt ∀ (of: FieldOf row Int) (x: Int) (r: row):
    ((Sql.atMost x).on of).not.holds r = (x < of.get r) :=
  cases

--| A row passes `(Sql.lessThan x).on field` exactly when the column is less
--| than `x`.
theorem Sql.lessThanHoldsInt ∀ (of: FieldOf row Int) (x: Int) (r: row):
    ((Sql.lessThan x).on of).holds r = (of.get r < x) :=
  cases

--| A row passes the opposite exactly when the column is `x` or more.
theorem Sql.notLessThanHoldsInt ∀ (of: FieldOf row Int) (x: Int) (r: row):
    ((Sql.lessThan x).on of).not.holds r = (x ≤ of.get r) :=
  cases

--| A row passes `(Sql.moreThan x).on field` exactly when the column is more
--| than `x`.
theorem Sql.moreThanHoldsInt ∀ (of: FieldOf row Int) (x: Int) (r: row):
    ((Sql.moreThan x).on of).holds r = (x < of.get r) :=
  cases

--| A row passes the opposite exactly when the column is `x` or less.
theorem Sql.notMoreThanHoldsInt ∀ (of: FieldOf row Int) (x: Int) (r: row):
    ((Sql.moreThan x).on of).not.holds r = (of.get r ≤ x) :=
  cases

--| A row passes the opposite of `(Sql.is x).on field` exactly when the column
--| isn't `x`, for a column of any type that is never written as null, as
--| [`Sql.isHolds`] has it.
theorem Sql.notIsHolds ∀ [auto stored: Sql.Stored a] [auto eq: DecEq a] (of: FieldOf row a) (x: a) (r: row)
    (never: ∀ (y: a) => (stored.write y).isNull = False):
    ((Sql.is x).on of).not.holds r = !(of.get r == x) :=
  match same: of.get r == x with | True | False => rewrite never x, never (of.get r)

--| A row passes `(Sql.is moment).on field` exactly when the column is that
--| moment.
theorem Sql.isHoldsInstant ∀ (of: FieldOf row Instant) (moment: Instant) (r: row):
    ((Sql.is moment).on of).holds r = (of.get r == moment) :=
  cases

--| A row passes the opposite exactly when the column is another moment.
theorem Sql.notIsHoldsInstant ∀ (of: FieldOf row Instant) (moment: Instant) (r: row):
    ((Sql.is moment).on of).not.holds r = !(of.get r == moment) :=
  cases

--| A row passes `(Sql.atMost moment).on field` exactly when the column's
--| moment is that one or earlier.
theorem Sql.atMostHoldsInstant ∀ (of: FieldOf row Instant) (moment: Instant) (r: row):
    ((Sql.atMost moment).on of).holds r = ((of.get r).sinceEpoch ≤ moment.sinceEpoch) :=
  cases

--| A row passes the opposite exactly when the column's moment is later.
theorem Sql.notAtMostHoldsInstant ∀ (of: FieldOf row Instant) (moment: Instant) (r: row):
    ((Sql.atMost moment).on of).not.holds r = (moment.sinceEpoch < (of.get r).sinceEpoch) :=
  cases

--| A row passes `(Sql.lessThan moment).on field` exactly when the column's
--| moment is earlier.
theorem Sql.lessThanHoldsInstant ∀ (of: FieldOf row Instant) (moment: Instant) (r: row):
    ((Sql.lessThan moment).on of).holds r = ((of.get r).sinceEpoch < moment.sinceEpoch) :=
  cases

--| A row passes the opposite exactly when the column's moment is that one
--| or later.
theorem Sql.notLessThanHoldsInstant ∀ (of: FieldOf row Instant) (moment: Instant) (r: row):
    ((Sql.lessThan moment).on of).not.holds r = (moment.sinceEpoch ≤ (of.get r).sinceEpoch) :=
  cases

--| A row passes `(Sql.moreThan moment).on field` exactly when the column's
--| moment is later.
theorem Sql.moreThanHoldsInstant ∀ (of: FieldOf row Instant) (moment: Instant) (r: row):
    ((Sql.moreThan moment).on of).holds r = (moment.sinceEpoch < (of.get r).sinceEpoch) :=
  cases

--| A row passes the opposite exactly when the column's moment is that one
--| or earlier.
theorem Sql.notMoreThanHoldsInstant ∀ (of: FieldOf row Instant) (moment: Instant) (r: row):
    ((Sql.moreThan moment).on of).not.holds r = ((of.get r).sinceEpoch ≤ moment.sinceEpoch) :=
  cases

--| A row passes `(Sql.is day).on field` exactly when the column is that
--| day. For the day of a moment, [`Sql.dayOfHolds`].
theorem Sql.isHoldsDate ∀ (of: FieldOf row Date) (day: Date) (r: row):
    ((Sql.is day).on of).holds r = (of.get r == day) :=
  cases

--| A row passes the opposite exactly when the column is another day.
theorem Sql.notIsHoldsDate ∀ (of: FieldOf row Date) (day: Date) (r: row):
    ((Sql.is day).on of).not.holds r = !(of.get r == day) :=
  cases

--| A row passes `(Sql.atLeast day).on field` exactly when the column's day
--| is that one or later.
theorem Sql.atLeastHoldsDate ∀ (of: FieldOf row Date) (day: Date) (r: row):
    ((Sql.atLeast day).on of).holds r = (day.days ≤ (of.get r).days) :=
  cases

--| A row passes the opposite exactly when the column's day is earlier.
theorem Sql.notAtLeastHoldsDate ∀ (of: FieldOf row Date) (day: Date) (r: row):
    ((Sql.atLeast day).on of).not.holds r = ((of.get r).days < day.days) :=
  cases

--| A row passes `(Sql.atMost day).on field` exactly when the column's day is
--| that one or earlier.
theorem Sql.atMostHoldsDate ∀ (of: FieldOf row Date) (day: Date) (r: row):
    ((Sql.atMost day).on of).holds r = ((of.get r).days ≤ day.days) :=
  cases

--| A row passes the opposite exactly when the column's day is later.
theorem Sql.notAtMostHoldsDate ∀ (of: FieldOf row Date) (day: Date) (r: row):
    ((Sql.atMost day).on of).not.holds r = (day.days < (of.get r).days) :=
  cases

--| A row passes `(Sql.lessThan day).on field` exactly when the column's day
--| is earlier.
theorem Sql.lessThanHoldsDate ∀ (of: FieldOf row Date) (day: Date) (r: row):
    ((Sql.lessThan day).on of).holds r = ((of.get r).days < day.days) :=
  cases

--| A row passes the opposite exactly when the column's day is that one or
--| later.
theorem Sql.notLessThanHoldsDate ∀ (of: FieldOf row Date) (day: Date) (r: row):
    ((Sql.lessThan day).on of).not.holds r = (day.days ≤ (of.get r).days) :=
  cases

--| A row passes `(Sql.moreThan day).on field` exactly when the column's day
--| is later.
theorem Sql.moreThanHoldsDate ∀ (of: FieldOf row Date) (day: Date) (r: row):
    ((Sql.moreThan day).on of).holds r = (day.days < (of.get r).days) :=
  cases

--| A row passes the opposite exactly when the column's day is that one or
--| earlier.
theorem Sql.notMoreThanHoldsDate ∀ (of: FieldOf row Date) (day: Date) (r: row):
    ((Sql.moreThan day).on of).not.holds r = ((of.get r).days ≤ day.days) :=
  cases

--| A row passes `(Sql.is text).on field` exactly when the column is that
--| text, letter for letter: `Ada` isn't `ada`.
theorem Sql.isHoldsText ∀ (of: FieldOf row Text) (text: Text) (r: row):
    ((Sql.is text).on of).holds r = (of.get r == text) :=
  cases

--| A row passes the opposite exactly when the column is another text.
theorem Sql.notIsHoldsText ∀ (of: FieldOf row Text) (text: Text) (r: row):
    ((Sql.is text).on of).not.holds r = !(of.get r == text) :=
  cases

--| The places of two texts compare as the texts do, so what is sent as
--| `collate "C"` is the program's own order of `Text`.
theorem Sql.codePointsCompare ∀ (first second: List Char):
    List.compareLex Int.compare (first.map (.toNat.toInt + 1) ++ [0]) (second.map (.toNat.toInt + 1) ++ [0])
      = Text.compareChars first second :=
  match first, second with
    | [], [] => byComputing
    | [], [_, .._] => byComputing
    | [_, .._], [] => byComputing
    | [x, ..first], [y, ..second] => rewrite Sql.codePointsCompare first second

--| A row passes `(Sql.byCodePoint field).atLeast text` exactly when the
--| column's text is that one or after it, in the order of `Text`.
theorem Sql.atLeastHoldsText ∀ (of: FieldOf row Text) (text: Text) (r: row):
    ((Sql.byCodePoint of).atLeast text).holds r = (text ≤ of.get r) :=
  rewrite Sql.codePointsCompare text.toList (of.get r).toList then cases

--| A row passes the opposite exactly when the column's text is before that
--| one.
theorem Sql.notAtLeastHoldsText ∀ (of: FieldOf row Text) (text: Text) (r: row):
    ((Sql.byCodePoint of).atLeast text).not.holds r = (of.get r < text) :=
  rewrite Sql.codePointsCompare text.toList (of.get r).toList, Text.compareFlip (of.get r) text then cases

--| A row passes `(Sql.byCodePoint field).atMost text` exactly when the
--| column's text is that one or before it.
theorem Sql.atMostHoldsText ∀ (of: FieldOf row Text) (text: Text) (r: row):
    ((Sql.byCodePoint of).atMost text).holds r = (of.get r ≤ text) :=
  rewrite Sql.codePointsCompare (of.get r).toList text.toList then cases

--| A row passes the opposite exactly when the column's text is after that
--| one.
theorem Sql.notAtMostHoldsText ∀ (of: FieldOf row Text) (text: Text) (r: row):
    ((Sql.byCodePoint of).atMost text).not.holds r = (text < of.get r) :=
  rewrite Sql.codePointsCompare (of.get r).toList text.toList, Text.compareFlip text (of.get r) then cases

--| A row passes `(Sql.byCodePoint field).lessThan text` exactly when the
--| column's text is before that one.
theorem Sql.lessThanHoldsText ∀ (of: FieldOf row Text) (text: Text) (r: row):
    ((Sql.byCodePoint of).lessThan text).holds r = (of.get r < text) :=
  rewrite Sql.codePointsCompare (of.get r).toList text.toList then cases

--| A row passes the opposite exactly when the column's text is that one or
--| after it.
theorem Sql.notLessThanHoldsText ∀ (of: FieldOf row Text) (text: Text) (r: row):
    ((Sql.byCodePoint of).lessThan text).not.holds r = (text ≤ of.get r) :=
  rewrite Sql.codePointsCompare (of.get r).toList text.toList, Text.compareFlip text (of.get r) then cases

--| A row passes `(Sql.byCodePoint field).moreThan text` exactly when the
--| column's text is after that one.
theorem Sql.moreThanHoldsText ∀ (of: FieldOf row Text) (text: Text) (r: row):
    ((Sql.byCodePoint of).moreThan text).holds r = (text < of.get r) :=
  rewrite Sql.codePointsCompare text.toList (of.get r).toList then cases

--| A row passes the opposite exactly when the column's text is that one or
--| before it.
theorem Sql.notMoreThanHoldsText ∀ (of: FieldOf row Text) (text: Text) (r: row):
    ((Sql.byCodePoint of).moreThan text).not.holds r = (of.get r ≤ text) :=
  rewrite Sql.codePointsCompare text.toList (of.get r).toList, Text.compareFlip (of.get r) text then cases
