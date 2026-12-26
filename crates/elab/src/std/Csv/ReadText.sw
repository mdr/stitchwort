import Csv.At (Start, Bare, Quoted, Closed)

-- What `Csv.text` writes, `Csv.read` reads back ([`Csv.readText`]). A file
-- of its own, so that programs that use `Csv` don't check these proofs.

--| Inside quotes, a field's written characters are read as the field, up to
--| its closing quote.
theorem Csv.escapedRead ∀ (chars field: List Char) (row: List Text) (rows: List (List Text)) (rest: List Char):
    Csv.readFrom Quoted field row rows (Csv.escapeOnto ['"', ..rest] chars)
      = Csv.readFrom Closed (List.reverseOnto chars field) row rows rest :=
  match chars with
    | [] => byComputing
    | [char, ..chars] =>
      match quote: char == '"' with
        | True =>
          let same: char = '"' := DecEq.sound quote
          rewrite same then Csv.escapedRead chars ['"', ..field] row rows rest
        | False => rewrite quote then Csv.escapedRead chars [char, ..field] row rows rest

--| Characters that need no quotes are read as they are.
theorem Csv.bareRead ∀ (chars field: List Char) (row: List Text) (rows: List (List Text)) (rest: List Char)
    (plain: chars.any Csv.special = False):
    Csv.readFrom Bare field row rows (chars ++ rest) = Csv.readFrom Bare (List.reverseOnto chars field) row rows rest :=
  match chars with
    | [] => byComputing
    | [char, ..chars] =>
      match char == ',', char == '"', char == '\n', char == '\r' with
        | False, False, False, False => Csv.bareRead chars [char, ..field] row rows rest plain

--| A field written in front of `rest` is read as the field, and the reader
--| then stands before `rest`: after no characters, after characters
--| without quotes, or after a closing quote. A fact of what is read from
--| each of the three is a fact of what is read from the field.
theorem Csv.fieldRead ∀ (chars: List Char) (row: List Text) (rows: List (List Text)) (rest: List Char)
    (motive: Result (List (List Text)) Text → Prop)
    (start: ∀ (none: chars = []) => motive (Csv.readFrom Start [] row rows rest))
    (bare: motive (Csv.readFrom Bare chars.reverse row rows rest))
    (closed: motive (Csv.readFrom Closed chars.reverse row rows rest)):
    motive (Csv.readFrom Start [] row rows (Csv.fieldOnto rest chars)) :=
  match special: chars.any Csv.special with
    | True => rewrite Csv.escapedRead chars [] row rows rest then closed
    | False =>
      match chars with
        | [] => start byComputing
        | [char, ..chars] =>
          match char == ',', char == '"', char == '\n', char == '\r' with
            | False, False, False, False => rewrite Csv.bareRead chars [char] row rows rest special then bare

--| A field of no characters is the empty text.
theorem Csv.noCharacters ∀ (field: Text) (none: field.toList = []): field = "" := Eq.cong Text.fromList none

--| A field before a comma is read into the row.
theorem Csv.fieldThenComma ∀ (field: Text) (row: List Text) (rows: List (List Text)) (rest: List Char):
    Csv.readFrom Start [] row rows (Csv.fieldOnto [',', ..rest] field.toList)
      = Csv.readFrom Start [] [field, ..row] rows rest :=
  let whole: Text.fromList field.toList.reverse.reverse = field := rewrite List.reverseReverse field.toList
  let ends := Eq.cong (field => Csv.readFrom Start [] [field, ..row] rows rest) whole
  Csv.fieldRead field.toList row rows
    [',', ..rest]
    (read => read = Csv.readFrom Start [] [field, ..row] rows rest)
    (none => rewrite Csv.noCharacters field none)
    ends
    ends

--| A field before a line end is the last of its row, unless the row would
--| be one of an empty field alone, which is written another way.
theorem Csv.fieldThenLine ∀ (field: Text) (row: List Text) (rows: List (List Text))
    (rest: List Char) (more: field.toList = [] → row = [] → Void):
    Csv.readFrom Start [] row rows (Csv.fieldOnto ['\r', '\n', ..rest] field.toList)
      = Csv.readFrom Start [] [] [[field, ..row].reverse, ..rows] rest :=
  let whole: Text.fromList field.toList.reverse.reverse = field := rewrite List.reverseReverse field.toList
  let ends := Eq.cong (field => Csv.readFrom Start [] [] [[field, ..row].reverse, ..rows] rest) whole
  Csv.fieldRead field.toList row rows
    ['\r', '\n', ..rest]
    (read => read = Csv.readFrom Start [] [] [[field, ..row].reverse, ..rows] rest)
    (none =>
      match row with
        | [] => (more none byComputing).impossible
        | [_, .._] => rewrite Csv.noCharacters field none)
    ends
    ends

--| The fields of a row are read into it, after those it has.
theorem Csv.fieldsRead ∀ (fields before: List Text) (rows: List (List Text)) (rest: List Char)
    (some: fields = [] → Void) (more: fields = [""] → before = [] → Void):
    Csv.readFrom Start [] before rows (Csv.fieldsOnto ['\r', '\n', ..rest] fields)
      = Csv.readFrom Start [] [] [List.reverseOnto before fields, ..rows] rest :=
  match fields with
    | [] => (some byComputing).impossible
    | [field] => Csv.fieldThenLine field before rows rest (none alone =>
      more (Eq.cong (field => [field]) (Csv.noCharacters field none)) alone)
    | [field, next, ..others] =>
      Eq.trans
        (Csv.fieldThenComma field before rows (Csv.fieldsOnto ['\r', '\n', ..rest] [next, ..others]))
        (Csv.fieldsRead [next, ..others] [field, ..before] rows rest (none => cases) (_ none => cases))

--| A row written in front of `rest` is read as that row.
theorem Csv.rowRead ∀ (row: List Text) (rows: List (List Text)) (rest: List Char):
    Csv.readFrom Start [] [] rows (Csv.rowOnto rest row) = Csv.readFrom Start [] [] [row, ..rows] rest :=
  match alone: row == [""] with
    | True => rewrite DecEq.sound alone
    | False =>
      match row with
        | [] => byComputing
        | [first, ..others] => Csv.fieldsRead [first, ..others] [] rows rest (none => cases) (same _ =>
          DecEq.soundFalse [first, ..others] [""] alone same)

--| The rows written are read, after those there.
theorem Csv.rowsRead ∀ (rows before: List (List Text)):
    Csv.readFrom Start [] [] before (Csv.chars rows) = Ok (List.reverseOnto before rows) :=
  match rows with
    | [] => byComputing
    | [row, ..rows] => rewrite Csv.rowRead row before (Csv.chars rows) then Csv.rowsRead rows [row, ..before]

--| Reading what was written gives the rows back, whatever is in them:
--| commas, quotes and line ends in a field, empty fields, and rows of no
--| fields or of different lengths.
--|
--| By induction on the rows ([`Csv.rowsRead`]), on a row's fields
--| ([`Csv.fieldsRead`]) and on a field's characters, in quotes
--| ([`Csv.escapedRead`]) or without ([`Csv.bareRead`]).
theorem Csv.readText ∀ (rows: List (List Text)): Csv.read (Csv.text rows) = Ok rows := Csv.rowsRead rows []
