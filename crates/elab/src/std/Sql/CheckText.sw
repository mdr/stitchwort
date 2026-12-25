import Sql.CheckText.Piece (Word, Named, Quoted, Sign, Round, Square)
import Sql.CheckText.Reading (Between, InWord, InSign, InQuotes, AtQuote)
import Sql.CheckText.Operand (Column, Number, Phrase)
import Sql.CheckText.Rule (Compares, OneOf, Together)

-- The text of a check as PostgreSQL shows it (`pg_get_constraintdef`), read
-- as far as a program can use it: the words a column may hold, and
-- comparisons a table can declare with `.withCheck` (Sql/CheckLine.sw). What is read here was
-- taken from PostgreSQL 17 and 18 (Sql/CheckTextTests.sw has each form), and
-- any text of another form is read as nothing.

--| A piece of a check's text: a word as it stands (a column, a type, a
--| number, `AND`), a column's name in quotation marks, a text in quotes, a
--| sign (`<=`, `::`, `,`), or what is in a pair of brackets.
type Sql.CheckText.Piece =
  | Word (text: Text)
  | Named (text: Text)
  | Quoted (text: Text)
  | Sign (text: Text)
  | Round (pieces: List Sql.CheckText.Piece)
  | Square (pieces: List Sql.CheckText.Piece)

--| Where a reader of a check's text is: between two pieces, in a word, in a
--| sign, in quotes, or after a quote that ends them unless another follows.
--| The characters read are latest first.
type Sql.CheckText.Reading =
  | Between
  | InWord (chars: List Char)
  | InSign (chars: List Char)
  | InQuotes (quote: Char) (chars: List Char)
  | AtQuote (quote: Char) (chars: List Char)

--| A check's text being read: the pieces at this depth of brackets, latest
--| first, and those of each depth outside it.
type Sql.CheckText.Reader = {
  reading: Sql.CheckText.Reading,
  pieces: List Sql.CheckText.Piece,
  outer: List (List Sql.CheckText.Piece)
}

--| The reader with the piece it was in the middle of ended.
def Sql.CheckText.Reader.ended (reader: Sql.CheckText.Reader): Sql.CheckText.Reader :=
  let add := (piece: Sql.CheckText.Piece) => { reader | reading = Between, pieces = [piece, ..reader.pieces] }
  match reader.reading with
    | Between => reader
    | InWord chars => add (Word (Text.fromList chars.reverse))
    | InSign chars => add (Sign (Text.fromList chars.reverse))
    | InQuotes _ _ => reader
    | AtQuote quote chars =>
      let text := Text.fromList chars.reverse
      add (if quote == '"' then Named text else Quoted text)

--| The reader at a character that starts a piece, or is a bracket, a comma
--| or a space. A bracket that nothing opened is kept as a sign, and then
--| nothing is read of the check.
def Sql.CheckText.Reader.start (reader: Sql.CheckText.Reader) (char: Char): Sql.CheckText.Reader :=
  let opened := { reader | pieces = [], outer = [reader.pieces, ..reader.outer] }
  let closed := (bracket: List Sql.CheckText.Piece → Sql.CheckText.Piece) =>
    match reader.outer with
      | [before, ..outer] => { reader | pieces = [bracket reader.pieces.reverse, ..before], outer }
      | [] => { reader | pieces = [Sign (Text.fromList [char]), ..reader.pieces] }
  match char with
    | '(' => opened
    | '[' => opened
    | ')' => closed (pieces => Round pieces)
    | ']' => closed (pieces => Square pieces)
    | ',' => { reader | pieces = [Sign ",", ..reader.pieces] }
    | _ =>
      if char == '\'' || char == '"' then { reader | reading = InQuotes char [] }
      else if char.isWhitespace then reader
      else if Sql.CheckText.inWord char then { reader | reading = InWord [char] }
      else { reader | reading = InSign [char] }

--| Whether the character can be in a word: a letter, a digit, `_`, `$` or
--| the point of a number.
def Sql.CheckText.inWord (char: Char): Bool := char.isAsciiAlphanumeric || char == '_' || char == '\$' || char == '.'

--| Read one more character. Two quotes inside quotes are one in the text.
def Sql.CheckText.Reader.step (reader: Sql.CheckText.Reader) (char: Char): Sql.CheckText.Reader :=
  match reader.reading with
    | Between => reader.start char
    | InWord chars =>
      if Sql.CheckText.inWord char then { reader | reading = InWord [char, ..chars] } else reader.ended.start char
    | InSign chars =>
      if Sql.CheckText.inWord char || char.isWhitespace || char ∈ ['(', ')', '[', ']', ',', '\'', '"'] then
        reader.ended.start char
      else { reader | reading = InSign [char, ..chars] }
    | InQuotes quote chars =>
      { reader | reading = if char == quote then AtQuote quote chars else InQuotes quote [char, ..chars] }
    | AtQuote quote chars =>
      if char == quote then { reader | reading = InQuotes quote [char, ..chars] } else reader.ended.start char

--| The pieces of a check's text, or nothing if a bracket or a quote is left
--| open.
def Sql.CheckText.pieces (check: Text): Option (List Sql.CheckText.Piece) :=
  let start: Sql.CheckText.Reader := { reading = Between, pieces = [], outer = [] }
  (check.toList.foldLeft start Sql.CheckText.Reader.step).ended
    |> match some | { reading = Between, pieces, outer = [] } => pieces.reverse

--| What a comparison compares: a column, with whether it is compared as a
--| text (`(code)::text`, as a `varchar` column is), a whole number, or a
--| text.
type Sql.CheckText.Operand =
  | Column (name: Text) (asText: Bool)
  | Number (value: Int)
  | Phrase (text: Text)

--| What a check says, where it is of a form a program can use: that two
--| things compare so, that a column is one of some texts, or two such
--| rules at once.
type Sql.CheckText.Rule =
  | Compares (left: Sql.CheckText.Operand) (sign: Text) (right: Sql.CheckText.Operand)
  | OneOf (column: Text) (words: List Text)
  | Together (first rest: Sql.CheckText.Rule)

--| Whether the pieces after `::` are a type of texts of any length. A cast
--| to `character varying(3)` cuts the text, so it is none.
def Sql.CheckText.isTextType: (type_: List Sql.CheckText.Piece) → Bool := matches
  | [Word "text"]
  | [Word "character", Word "varying"]

--| Whether the pieces after `::` are a type of whole numbers.
def Sql.CheckText.isWholeType: (type_: List Sql.CheckText.Piece) → Bool := matches
  | [Word "bigint"]
  | [Word "integer"]
  | [Word "smallint"]

--| The pieces between those that `parts` them.
def Sql.CheckText.piecesBetween (pieces: List Sql.CheckText.Piece) (parts: Sql.CheckText.Piece → Bool):
    List (List Sql.CheckText.Piece) :=
  pieces.foldRight [[]] (piece split =>
    match split with
      | [first, ..rest] => if parts piece then [[], first, ..rest] else [[piece, ..first], ..rest]
      | [] => [[piece]])

--| A column's name as PostgreSQL shows one without quotation marks: small
--| letters, digits, `_` and `$`. What it writes in capitals
--| (`CURRENT_USER`, `NULL`) is no column, nor are `true` and `false`, which
--| as columns' names would be quoted.
def Sql.CheckText.isPlainName (word: Text): Bool :=
  let chars := word.toList
  chars.all (char => char.isAsciiLowercase || char.isAsciiDigit || char == '_' || char == '\$')
    && !(chars.head.any .isAsciiDigit)
    && word ∉ ["true", "false"]

--| One side of a comparison, without the brackets and the casts PostgreSQL
--| puts around it, or nothing for any other expression.
def Sql.CheckText.operand: (pieces: List Sql.CheckText.Piece) → Option Sql.CheckText.Operand
  | [Named name] => Some (Column name False)
  | [Word word] =>
    if Sql.CheckText.isPlainName word then Some (Column word False)
    else
      let value <- word.toInt
      Some (Number value)
  | [Round inner] => Sql.CheckText.operand inner
  | [Quoted text, Sign "::", ..type_] =>
    if Sql.CheckText.isTextType type_ then Some (Phrase text)
    else if Sql.CheckText.isWholeType type_ then text.toInt.map (value => Number value)
    else None
  | [Round inner, Sign "::", ..type_] =>
    match Sql.CheckText.operand inner with
      | Some (Column name _) => if Sql.CheckText.isTextType type_ then Some (Column name True) else None
      | Some (Phrase text) => if Sql.CheckText.isTextType type_ then Some (Phrase text) else None
      | Some (Number value) => if Sql.CheckText.isWholeType type_ then Some (Number value) else None
      | None => None
  | _ => None

--| The texts of an array, `ARRAY['owner'::text, 'reader'::text]`, or nothing
--| if one of its items is no text (a `NULL` among them, with which no value
--| breaks the check).
def Sql.CheckText.words: (pieces: List Sql.CheckText.Piece) → Option (List Text)
  | [Word "ARRAY", Square items] =>
    ((Sql.CheckText.piecesBetween items (matches
      | Sign ",")).map
      (item =>
        match Sql.CheckText.operand item with
          | Some (Phrase text) => Some text
          | _ => None)).allSome
  | [Round inner] => Sql.CheckText.words inner
  | [Round inner, Sign "::", Word "text", Square []] => Sql.CheckText.words inner
  | _ => None

--| Whether the piece is a sign that compares two values.
def Sql.CheckText.compares: (piece: Sql.CheckText.Piece) → Bool := matches | Sign ("=" | "<>" | "<" | ">" | "<=" | ">=")

--| What the pieces say, or nothing if they are of another form.
def Sql.CheckText.rule (pieces: List Sql.CheckText.Piece): Option Sql.CheckText.Rule := match pieces with
  | [Round inner] => Sql.CheckText.rule inner
  | [Round first, Word "AND", ..rest] =>
    let one <- Sql.CheckText.rule first
    let others <- Sql.CheckText.rule rest
    Some (Together one others)
  | _ =>
    match pieces.span (piece => !(Sql.CheckText.compares piece)) with
      | (left, [Sign "=", Word "ANY", Round array]) =>
        (match Sql.CheckText.operand left with
          | Some (Column name _) => (Sql.CheckText.words array).map (words => OneOf name words)
          | _ => None)
      | (left, [Sign sign, ..right]) =>
        let one <- Sql.CheckText.operand left
        let other <- Sql.CheckText.operand right
        Some (Compares one sign other)
      | _ => None

--| What a check says, by its text as the database shows it (`CHECK ((grams >
--| 0))`), or nothing if it is of a form that isn't read: a call of a
--| function, `OR`, `IS NULL`, arithmetic, a list of numbers, and any other.
def Sql.CheckText.read (check: Text): Option Sql.CheckText.Rule := match Sql.CheckText.pieces check with
  | Some [Word "CHECK", Round rule] => Sql.CheckText.rule rule
  | _ => None

--| The words that the rule lists for one column, if that is all it does:
--| `role in ('owner', 'reader')`, and `role = 'owner'`, which is how the
--| database keeps a list of one.
def Sql.CheckText.Rule.listed: (rule: Sql.CheckText.Rule) → Option (Text, List Text) := match some
  | OneOf column words => (column, words)
  | Compares (Column name _) "=" (Phrase word) => (name, [word])
