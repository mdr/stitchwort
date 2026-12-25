import Sql.Kind (TextKind)
import Sql.Value (Words)
import Sql.Wrong (NotAWord)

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
  fits = x => Sql.Plain.ofText.fits (spelling.word x),
  sentAs = x => byComputing,
  back = x => rewrite spelling.readWord x
}

--| [`Spelling.plain`] as a column that is never null: a null there is not
--| read.
def Spelling.stored (spelling: Spelling a): Sql.Stored a := Sql.Stored.ofPlain [plain := spelling.plain]
