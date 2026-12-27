import Sql.Kind (TextKind)
import Sql.Value (Words)
import Sql.Wrong (NotAWord)
import Sql.Unheld (HasU0000, WordOfAnother)

-- A type with a `Spelling` as a column of a database: a text, one of its
-- words.

--| A type whose values are held in a `text` column as their words. A text
--| in the column that is none of them is not read, and what is said names
--| the column, the text and the words: `members.role: "boss" is no word of
--| the type here, whose words are "owner", "editor" or "reader"`. For a
--| column that is never null, [`Spelling.stored`] alone is enough; an
--| `Option` of the type is a column where the type has this one too.
--|
--|   import Std (Spelling, Sql)
--|
--|   type Role = | Owner | Editor
--|
--|   def Role.spelling: Spelling Role := Spelling.of (match | Owner => "owner" | Editor => "editor")
--|
--|   instance Role.plain: Sql.Plain Role := Role.spelling.plain
--|   instance Role.stored: Sql.Stored Role := Role.spelling.stored
--|
--| Where the schema has a check that lists the column's words,
--| [`Sql.Table.faults`] compares it with these ([`Sql.Schema.wordsOf`]).
def Spelling.plain (spelling: Spelling a): Sql.Plain a := {
  kind = TextKind,
  write = x => Words (spelling.word x),
  text = spelling.word,
  read = text => (spelling.read text).toResult (NotAWord text spelling.words),
  unheld = Sql.Plain.ofText.unheld ∘ spelling.word,
  sentAs = x => byComputing,
  back = x => rewrite spelling.readWord x
}

--| [`Spelling.plain`] as a column that is never null: a null there is not
--| read.
def Spelling.stored (spelling: Spelling a): Sql.Stored a := Sql.Stored.ofPlain [plain := spelling.plain]

--| Why a column can't hold a value that it can't: its word is a known one,
--| held by the constructor for the others, or has U+0000 in it.
def Spelling.Open.unheldFor (spelling: Spelling.Open a) (x: a): Sql.Unheld :=
  let word := spelling.word x
  if !(spelling.knows x) && (spelling.readKnown word).isSome then WordOfAnother word else HasU0000

--| A type of known words and others ([`Spelling.Open`]) as a column: a
--| `text` that holds the word, whichever it is. Any text there is read.
--|
--|   import Std (Json, Spelling, Sql)
--|
--|   @[json, json.names "snake_case"]
--|   type Status = | Pending | Succeeded | @[json.other] Other (word: Text)
--|
--|   def Status.spelling: Spelling.Open Status := Json.openSpelling Other cases
--|
--|   instance Status.plain: Sql.Plain Status := Status.spelling.plain
--|   instance Status.stored: Sql.Stored Status := Status.spelling.stored
--|
--| `Other "pending"`, which would be read back as `Pending`, can't be
--| stored: a write of it is refused with `CantHold` and nothing is sent, as
--| one of a text with U+0000 is. The reason names the word
--| (`Sql.Unheld.WordOfAnother "pending"`). A condition that asks for it passes no row,
--| in the model and in the database. A value that `Status.spelling.read` gives
--| is never one ([`Spelling.Open.fitsRead`]).
def Spelling.Open.plain (spelling: Spelling.Open a): Sql.Plain a := {
  kind = TextKind,
  write = x => Words (spelling.columnText x),
  text = spelling.columnText,
  read = text => Ok (spelling.ofColumnText text),
  unheld = x => (spelling.unheldFor x).unless (Sql.fitsText (spelling.columnText x)),
  sentAs = x => byComputing,
  back = x => rewrite spelling.columnBack x
}

--| [`Spelling.Open.plain`] as a column that is never null: a null there is
--| not read.
def Spelling.Open.stored (spelling: Spelling.Open a): Sql.Stored a := Sql.Stored.ofPlain [plain := spelling.plain]

--| A text that a column can hold is, read as a value of the type, one that
--| the type's column can hold.
theorem Spelling.Open.fitsRead ∀ (spelling: Spelling.Open a) (text: Text)
    (fits: Sql.Plain.ofText.fits text = True):
    spelling.stored.fits (spelling.read text) = True :=
  let clean: Spelling.Open.isMarked text = False := match text with
    | "\u{0}" ++ _ => (Bool.falseNotTrue fits).impossible
    | _ => byComputing
  let holds: Sql.fitsText text = True := Eq.trans (HasU0000.unlessNone (Sql.fitsText text)).flipped fits
  rewrite spelling.columnTextOfRead text clean, holds
