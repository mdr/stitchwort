import Sql.Answer (Known, Cells, Broken)
import Sql.Mark (Unmeant)
import Sql.Way (Kept, Reversed)

--| Runs the written statement through the [`Sql`] ability and reads its
--| rows. A database answers it. The model can't: a text says nothing of
--| what it means there, so on the model this is a `Fail` that says so,
--| never an empty answer. To run it on the model too, give it a meaning
--| ([`Sql.Checked.meaning`]).
--|
--| Nothing can be proved with [`Sql.keeps`], or its likes, of a program
--| that gets here on the model: a database would answer, and what the
--| program does with the rows no proof has looked at. The goal is then
--| [`Sql.NeedsMeaning`] of the text, which nothing proves, and a meaning
--| is what takes it away. A theorem stated on [`Sql.onModel`] itself is
--| not refused, and says nothing of what the program does on a database
--| once the rows are there: state it with [`Sql.keeps`].
--|
--|   import Std (Fail, Sql, byDecision)
--|   import Std.Sql.Kind (TextKind)
--|   import Std.Sql.Way (Kept)
--|
--|   def schema: Sql.Schema := {
--|     tables = [
--|       {
--|         name = "seats",
--|         columns = [{ name = "who", kind = TextKind, nullable = False }],
--|         key = ["who"],
--|         unique = [],
--|         references = []
--|       }
--|     ]
--|   }
--|
--|   def others: Sql.Checked schema Text Text := {
--|     written = Sql.written "select who from seats where who <> $1" (Sql.Shape.of ((who: Text) => who) |> .column "who" (who => who)),
--|     fits = byDecision
--|   }
--|
--|   test "on the model a text without a meaning doesn't answer" :=
--|     (Sql.onModel ["ada"] Kept (() => Fail.toResult (() => others.fetch "ada"))).snd.isErr
def Sql.Checked.fetch [schema: Sql.Schema]
    (checked: Sql.Checked schema input row) (values: input):
    {Sql db, Fail} List row :=
  match Sql.ask (checked.statement values) with
    | Known _ _ =>
      let _ := Sql.mark (Unmeant checked.written.text)
      Fail.fail (Sql.Checked.unmeant checked.written.text)
    | Cells heading rows =>
      match checked.answer heading rows with
        | Ok answer => answer
        | Err unread => Sql.unreadable unread
    | Broken why => Fail.fail why

--| What a written statement with no meaning fails with on the model.
def Sql.Checked.unmeant (text: Text): Text :=
  "this SQL text has no meaning on the model, so the model can't answer it: give it one with `.meaning`, or run it on a database: ${text}"

--| A written statement with what its author says it means: for the
--| values given, the way round the model answers, and a state, the rows.
--| A database is sent the text and never sees `means`; the model uses
--| `means` and never reads the text. Nothing checks one against the
--| other: that they agree is the author's word, and every theorem about a
--| program that fetches this leans on it. Made by
--| [`Sql.Checked.meaning`].
@[audit.byWord]
type Sql.Meant (schema: Sql.Schema) (db: Type) (input: Type) (row: Type) = {
  checked: Sql.Checked schema input row,
  means: input → Sql.Way → db → List row
}

--| The statement with a meaning on the model, written beside it as a
--| plain function. The meaning is trusted, not checked against the text:
--| keep it next to the text, and keep it small. Where the text doesn't
--| fix the order of its rows, `means` should use the way it is given
--| (`way.arrange`, once, of the rows it answers), so that a test run both
--| ways round catches a program leaning on an order the database doesn't
--| promise, and a theorem about every way is about every order.
--|
--| With `schema` and `others` as at [`Sql.Checked.fetch`]:
--|
--|   import Std.Sql.Way (Reversed)
--|
--|   def othersMeant: Sql.Meant schema (List Text) Text Text :=
--|     others.meaning (me way seats => way.arrange (seats.filter (who => !(who == me))))
--|
--|   test "on the model the meaning answers" :=
--|     (Sql.onModel ["ada", "bob", "cy"] Reversed (() => Fail.toResult (() => othersMeant.fetch "ada"))).snd == Ok ["cy", "bob"]
@[audit.byWord]
def Sql.Checked.meaning [schema: Sql.Schema]
    (checked: Sql.Checked schema input row) (means: input → Sql.Way → db → List row):
    Sql.Meant schema db input row :=
  { checked, means }

--| The statement with these values as a read: what is sent, what it
--| means on the model, and how a database's answer is read.
def Sql.Meant.reading [schema: Sql.Schema]
    (meant: Sql.Meant schema db input row) (values: input):
    Sql.Reading db (List row) :=
  { statement = meant.checked.statement values, means = meant.means values, read = meant.checked.answer }

--| Runs the statement: a database answers the text, the model answers
--| with the meaning given.
def Sql.Meant.fetch [schema: Sql.Schema]
    (meant: Sql.Meant schema db input row) (values: input):
    {Sql db, Fail} List row :=
  (meant.reading values).fetch

--| On the model, fetching a statement with a meaning answers what the
--| meaning says, and leaves the state as it was. A proof about a program
--| that fetches one starts here.
theorem Sql.Meant.fetchOnModel ∀ [schema: Sql.Schema]
    (meant: Sql.Meant schema db input row)
    (values: input) (way: Sql.Way) (state: db):
    Sql.onModel state way (() => Fail.toResult (() => meant.fetch values))
      = (state, Ok (meant.means values way state)) :=
  byComputing

--| On the model, fetching a statement with no meaning fails, saying so:
--| it never answers rows nobody gave it.
theorem Sql.Checked.fetchOnModel ∀ [schema: Sql.Schema]
    (checked: Sql.Checked schema input row)
    (values: input) (way: Sql.Way) (state: db):
    Sql.onModel state way (() => Fail.toResult (() => checked.fetch values))
      = (state, Err (Sql.Checked.unmeant checked.written.text)) :=
  byComputing

--| For this library's tests: a table of who has a seat.
def Sql.Meant.exampleSchema: Sql.Schema := {
  tables = [
    {
      name = "seats",
      columns = [{ name = "who", kind = Sql.Kind.TextKind, nullable = False }],
      key = ["who"],
      unique = [],
      references = []
    }
  ]
}

--| For this library's tests: everyone seated but one.
def Sql.Meant.exampleOthers: Sql.Checked Sql.Meant.exampleSchema Text Text := {
  written = Sql.written "select who from seats where who <> $1"
    (Sql.Shape.of ((who: Text) => who) |> .column "who" (who => who)),
  fits = byDecision
}

--| [`Sql.Meant.exampleOthers`] with its meaning on a list of names.
def Sql.Meant.exampleMeant: Sql.Meant Sql.Meant.exampleSchema (List Text) Text Text :=
  Sql.Meant.exampleOthers.meaning (me way seats => way.arrange (seats.filter (who => !(who == me))))

test "Sql.Checked.fetch: on the model a text with no meaning fails and says which text" :=
  (Sql.onModel ["ada", "bob"] Kept (() => Fail.toResult (() => Sql.Meant.exampleOthers.fetch "ada"))).snd
    == Err
        "this SQL text has no meaning on the model, so the model can't answer it: give it one with `.meaning`, or run it on a database: select who from seats where who <> $1"

test "Sql.Meant.fetch: on the model the meaning answers, the way round the model is asked" :=
  (Sql.onModel ["ada", "bob", "cy"] Kept (() => Fail.toResult (() => Sql.Meant.exampleMeant.fetch "ada"))).snd
    == Ok ["bob", "cy"]
    ∧ (Sql.onModel ["ada", "bob", "cy"] Reversed (() => Fail.toResult (() => Sql.Meant.exampleMeant.fetch "ada"))).snd
      == Ok ["cy", "bob"]

test "Sql.Meant.reading: what is sent is the text, with the values apart" :=
  (Sql.Meant.exampleMeant.reading "ada").statement
    == { text = "select who from seats where who <> $1", values = [Sql.Value.Words "ada"] }
