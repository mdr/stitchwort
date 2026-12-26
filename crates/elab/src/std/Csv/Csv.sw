import Csv.At (Start, Bare, Quoted, Closed)

--| `Csv`: rows of texts as comma-separated values, and back, by RFC 4180
--| (https://www.rfc-editor.org/rfc/rfc4180).
--|
--|   import Std (Csv)
--|
--|   test "written" :=
--|     Csv.text [["name", "note"], ["Zoë", "say \"hi\", then go"]]
--|       == "name,note\r\nZoë,\"say \"\"hi\"\", then go\"\r\n"
--|
--|   test "read back" := Csv.read "name,note\r\nZoë,\"a, b\"\r\n" == Ok [["name", "note"], ["Zoë", "a, b"]]
--|
--| A row is a list of texts, so what a number or a day looks like is the
--| program's to say: `[invoice.day.text, "${invoice.total}"]`. The first
--| row is usually the columns' names. [`Csv.read`] gives back exactly the
--| rows that [`Csv.text`] wrote ([`Csv.readText`]). A service answers with
--| one so: `Http.okText "text/csv; charset=utf-8" (Csv.text rows)`.
--|
--| **Spreadsheets run formulas.** A cell that begins with `=`, `+`, `-` or
--| `@` is a formula to Excel and its like, quoted or not, and a formula can
--| send the sheet's other cells to somebody else
--| (https://owasp.org/www-community/attacks/CSV_Injection). RFC 4180 has
--| no way to say "this is text", so [`Csv.text`] leaves such a cell as it
--| is: `-5` may well be a number. Where a cell holds what a stranger wrote
--| (a name, a note) and people will open the file in a spreadsheet, write
--| the cell with [`Csv.notFormula`].

--| Whether a field with this character in it must stand in quotes: a
--| comma, a quote or part of a line end (RFC 4180 §2, rule 6).
def Csv.special (char: Char): Bool := char == ',' ∨ char == '"' ∨ char == '\n' ∨ char == '\r'

--| A field's characters inside its quotes, each quote written twice (rule
--| 7), in front of `rest`.
def Csv.escapeOnto (rest: List Char): (chars: List Char) → List Char
  | [] => rest
  | [char, ..chars] =>
    if char == '"' then ['"', '"', ..Csv.escapeOnto rest chars] else [char, ..Csv.escapeOnto rest chars]

--| A field in front of `rest`, in quotes if it needs them.
def Csv.fieldOnto (rest chars: List Char): List Char :=
  if chars.any Csv.special then ['"', ..Csv.escapeOnto ['"', ..rest] chars] else chars ++ rest

--| A row's fields with commas between them, in front of `rest`.
def Csv.fieldsOnto (rest: List Char): (row: List Text) → List Char
  | [] => rest
  | [field] => Csv.fieldOnto rest field.toList
  | [field, next, ..more] => Csv.fieldOnto [',', ..Csv.fieldsOnto rest [next, ..more]] field.toList

--| A row and its line end, in front of `rest`. A row of one empty field is
--| `""`, to tell it from a row of none, which is an empty line.
def Csv.rowOnto (rest: List Char) (row: List Text): List Char :=
  if row == [""] then ['"', '"', '\r', '\n', ..rest] else Csv.fieldsOnto ['\r', '\n', ..rest] row

--| The rows' characters.
def Csv.chars (rows: List (List Text)): List Char := rows.foldRight [] (row rest => Csv.rowOnto rest row)

--| The rows as CSV, a line for each, every line ended with CR LF as RFC
--| 4180 has it.
--|
--| A field stands in quotes only if it has a comma, a quote or a line end
--| in it. What a cell says is never changed: about one that a spreadsheet
--| would run as a formula, see [`Csv.notFormula`].
def Csv.text (rows: List (List Text)): Text := Text.fromList (Csv.chars rows)

--| Whether a spreadsheet may take a cell that begins with this character
--| for a formula, by OWASP's list: `=`, `+`, `-`, `@`, a tab, a line end's
--| two, and the full-width `＝＋－＠`.
def Csv.startsFormula (char: Char): Bool := char ∈ ['=', '+', '-', '@', '\t', '\r', '\n', '＝', '＋', '－', '＠']

--| The cell with a `'` in front if a spreadsheet might take it for a
--| formula ([`Csv.startsFormula`]), and any other cell as it is:
--| `[Csv.notFormula customer.name, "${total}"]`. For cells of text that
--| somebody else wrote.
--|
--| **It changes the data**: the `'` is part of the cell for every program
--| that reads the file, so `-5` is `'-5` and no longer a number, and a file
--| for another program is better left alone. OWASP, whose advice this is,
--| says that no way is safe in every spreadsheet, and that Excel may lose the
--| protection when it saves the file and opens it again.
def Csv.notFormula (cell: Text): Text := match cell.toList with
  | [first, .._] => if Csv.startsFormula first then "'" ++ cell else cell
  | [] => cell

--| Where in a field the reader stands: before its first character, in one
--| without quotes, inside quotes, or after a quote that closes it (or is
--| the first of two that write one).
type Csv.At = | Start | Bare | Quoted | Closed

--| The row that ends here: `row` holds its earlier fields, the last first,
--| and `field` the characters of the last, the last first. An empty line
--| is a row of no fields.
def Csv.ended (at: Csv.At) (field: List Char) (row: List Text): List Text := match at, row with
  | Start, [] => []
  | _, _ => [Text.fromList field.reverse, ..row].reverse

--| Reads on from `at`, with the field, the row and the rows so far, each
--| the last first.
@[tailrec]
def Csv.readFrom (at: Csv.At) (field: List Char) (row: List Text) (rows: List (List Text)):
    (chars: List Char) → Result (List (List Text)) Text
  | [] =>
    match at, row with
      | Quoted, _ => Err "row ${rows.length + 1}: a quote that is never closed"
      | Start, [] => Ok rows.reverse
      | _, _ => Ok [Csv.ended at field row, ..rows].reverse
  | [char, ..rest] =>
    match at with
      | Quoted =>
        if char == '"' then Csv.readFrom Closed field row rows rest
        else Csv.readFrom Quoted [char, ..field] row rows rest
      | _ =>
        if char == ',' then Csv.readFrom Start [] [Text.fromList field.reverse, ..row] rows rest
        else if char == '\n' then Csv.readFrom Start [] [] [Csv.ended at field row, ..rows] rest
        else if char == '\r' then
          match rest with
            | ['\n', ..after] => Csv.readFrom Start [] [] [Csv.ended at field row, ..rows] after
            | _ => Err "row ${rows.length + 1}: a carriage return with no line feed after it"
        else if char == '"' then
          match at with
            | Start => Csv.readFrom Quoted [] row rows rest
            | Closed => Csv.readFrom Quoted ['"', ..field] row rows rest
            | _ => Err "row ${rows.length + 1}: a quote in a field that doesn't begin with one"
        else
          match at with
            | Closed => Err "row ${rows.length + 1}: '${char}' after a field's closing quote"
            | _ => Csv.readFrom Bare [char, ..field] row rows rest

--| The rows of a CSV text: fields between commas, in quotes or not, each
--| row on a line. A line may end with CR LF or with LF alone, and the last
--| needs no end. Spaces belong to the field they are in (RFC 4180 §2, rule
--| 4). An empty line is a row of no fields.
--|
--| `Err` says what isn't CSV, and in which row, the first being 1: `row 2:
--| a quote that is never closed`. Rows of different lengths are read as
--| they are, and a byte order mark, which some spreadsheets write first, is
--| part of the first field.
def Csv.read (text: Text): Result (List (List Text)) Text := Csv.readFrom Start [] [] [] text.toList

test "Csv.text: quotes only where a field needs them, and CR LF after every row" :=
  Csv.text [["name", "note", "sum"], ["Zoë", "a, b", "1.25"], ["say \"hi\"", "two\r\nlines", ""], [" x ", "\"", ","]]
    == "name,note,sum\r\nZoë,\"a, b\",1.25\r\n\"say \"\"hi\"\"\",\"two\r\nlines\",\r\n x ,\"\"\"\",\",\"\r\n"
    ∧ Csv.text [] == ""
    ∧ Csv.text [[], [""], ["", ""]] == "\r\n\"\"\r\n,\r\n"

test "Csv.read: lines ended with LF, a last line with no end, and quotes that weren't needed" :=
  Csv.read "a,b\n\"c\",\"d \"\"e\"\"\"\n\n,\nlast" == Ok [["a", "b"], ["c", "d \"e\""], [], ["", ""], ["last"]]
    ∧ Csv.read "" == Ok []
    ∧ Csv.read "a," == Ok [["a", ""]]
    ∧ Csv.read "\"\"" == Ok [[""]]

test "Csv.read: what isn't CSV, and in which row" :=
  ["a\n\"b", "a\"b", "\"a\"b", "a\rb"].map Csv.read
    == [
      Err "row 2: a quote that is never closed",
      Err "row 1: a quote in a field that doesn't begin with one",
      Err "row 1: 'b' after a field's closing quote",
      Err "row 1: a carriage return with no line feed after it"
    ]

test "Csv.notFormula: a mark before what a spreadsheet might run, and other cells as they are" :=
  ["=1+1", "+44 20", "-5", "@sum", "\tx", "＝1", "ada", "a=b", "", "'=1"].map Csv.notFormula
    == ["'=1+1", "'+44 20", "'-5", "'@sum", "'\tx", "'＝1", "ada", "a=b", "", "'=1"]
