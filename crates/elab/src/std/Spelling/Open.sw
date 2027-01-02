-- A list of words that may grow: known words, and a constructor for the rest.

--| One of the words that are known, or another: how a type such as
--|
--|   import Std (Json, Spelling, Sql)
--|
--|   @[json, json.names "snake_case"]
--|   type Status = | Pending | Succeeded | @[json.other] Other (word: Text)
--|
--|   def Status.spelling: Spelling.Open Status := Json.openSpelling Other cases
--|
--|   instance Status.stored: Sql.Stored Status := Status.spelling.stored
--|
--|   test "read" := ["pending", "lost"].map Status.spelling.read == [Pending, Other "lost"]
--|
--| is written as a text and read back. It is for words that somebody else
--| may add to; a closed set of words has a [`Spelling`], which refuses any
--| other. [`Json.openSpelling`] takes the words from `@[json]`, and
--| [`Spelling.Open.of`] takes them from a function, for a type that isn't
--| marked.
--|
--| Every text is read ([`Spelling.Open.read`]), and what is read is written
--| as the text it was read from ([`Spelling.Open.wordOfRead`]), so it is read
--| back ([`Spelling.Open.readBack`]).
--|
--| One kind of value is never read from a text: an `Other` that holds a known
--| word, `Other "pending"`. Its word is `Pending`'s, so written as text it is
--| read as `Pending`. Make a value from a text with `read`, not with `Other`,
--| and there is none. What becomes of one:
--|
--| - [`Spelling.Open.stored`] and [`Spelling.Open.plain`], a column of a
--|   database: it is refused, as a number too large for the column is
--|   (`Sql.Clash.CantHold`, which names the word), so what is stored is always read back.
--| - [`Http.Hole.openSpelled`], a segment of an address or a query
--|   parameter: it is written as its word.
--| - `Json.Codec` and `Json.Key`, which `@[json]` gives: the same.
--|
--| `knows` says whether a value is one of `known`, the values with a word of
--| their own. The rest are laws, which the two functions above find.
type Spelling.Open (a: Type) = {
  word: a → Text,
  other: Text → a,
  known: List a,
  knows: a → Bool,
  listed: ∀ (x ∈ known) => knows x = True,
  back: ∀ (x: a) (among: knows x = True) => known.find (y => word y == word x) = Some x,
  clean: ∀ (x: a) (among: knows x = True) => Spelling.Open.isMarked (word x) = False,
  rest: ∀ (x: a) (unlisted: knows x = False) => x = other (word x),
  kept: ∀ (text: Text) => word (other text) = text
}

--| Whether a text begins with U+0000, which no database's text can hold.
--| [`Spelling.Open.columnText`] puts it before a word that is not the
--| value's own.
def Spelling.Open.isMarked: (text: Text) → Bool := matches | "\u{0}" ++ _

--| That each text is given back as it is: `told` is the word of the other
--| constructor with that text. [`Spelling.Open.of`] asks for it, and it is
--| found by computing.
type Spelling.Open.Keeps (told: Text → Text): Prop = {
  same: ∀ (text: Text) => told text = text
}

--| Finds a [`Spelling.Open.Keeps`] by comparing `told text` with the text.
instance Spelling.Open.decKeeps: Decidable (Spelling.Open.Keeps (text => text)) :=
  { holds = True, sound = yes => { same = text => byComputing }, complete = given => byComputing }

--| Whether a known value's word is its own, and can be stored.
def Spelling.Open.isApart (word: a → Text) (known: List a) [auto same: DecEq a] (x: a): Bool :=
  !(Spelling.Open.isMarked (word x)) && known.find (y => word y == word x) == Some x

--| The fault in the word of a known value.
def Spelling.Open.fault (word: Text): Text :=
  if Spelling.Open.isMarked word then "${Show.quoteText word} begins with U+0000, which no database can hold"
  else Spelling.shared word

--| What stops `word` from being a spelling of the values `known`, in words:
--| each word that more than one of them has, or that begins with U+0000.
def Spelling.Open.faults (word: a → Text) (known: List a) [auto same: DecEq a]: List Text :=
  known.filter (x => !(Spelling.Open.isApart word known x)) |> .map (Spelling.Open.fault ∘ word)

--| Without [`Spelling.Open.faults`], a known value is found by its word.
theorem Spelling.Open.backOfApart ∀ [word: a → Text] [known: List a] [auto same: DecEq a]
    (apart: Spelling.Open.faults word known = []) (x: a)
    (member: x ∈ known):
    (known.find (y => word y == word x) = Some x) ∧ (Spelling.Open.isMarked (word x) = False) :=
  match fine: Spelling.Open.isApart word known x with
    | True => Both (DecEq.sound (Bool.andRight fine)) (Bool.notTrue _ (Bool.andLeft fine))
    | False =>
      let kept: x ∈ known.filter (x => !(Spelling.Open.isApart word known x)) :=
        List.memFilterIntro known _ member (rewrite fine)
      let listed: Spelling.Open.fault (word x) ∈ Spelling.Open.faults word known :=
        List.memMapIntro _ x kept (Spelling.Open.fault ∘ word)
      (rewrite apart at listed then listed).impossible

--| The spelling of the values `known`, each written as `word` of it, and of
--| any other word, held by the constructor `other`. For a type marked
--| `@[json]`, [`Json.openSpelling`] has less to write.
--|
--|   import Std (Spelling)
--|
--|   type Colour = | Red | Blue | Named (name: Text)
--|
--|   def Colour.spelling: Spelling.Open Colour :=
--|     Spelling.Open.of [Red, Blue] (match | Red => "red" | Blue => "blue" | Named name => name) Named cases
--|
--| `rest`, that a value not in `known` is an `other`, is `cases`, which looks
--| at each constructor: one left out of `known` is an error there. Two values
--| with one word are refused, naming the word ([`Spelling.Open.faults`]).
@[
  auto.help "each value with a word of its own belongs in the list, the first argument, and only the others are made by the third: if this is about a value left out of the list, add it there"
]
def Spelling.Open.of (known: List a) (word: a → Text) (other: Text → a)
    (rest: ∀ (x: a) (unlisted: x ∉ known) => x = other (word x)) [auto same: DecEq a]
    [auto kept: Spelling.Open.Keeps (text => word (other text))]
    [auto apart: Spelling.Open.faults word known = []]:
    Spelling.Open a :=
  {
    word,
    other,
    known,
    knows = x => x ∈ known,
    listed = x member => (List.decMem x known).complete member,
    back = x among => (Spelling.Open.backOfApart apart x among.read).left,
    clean = x among => (Spelling.Open.backOfApart apart x among.read).right,
    rest = x unlisted => rest x unlisted.read,
    kept = kept.same
  }

--| The known words, in order.
def Spelling.Open.words (spelling: Spelling.Open a): List Text := spelling.known.map spelling.word

--| The known value whose word the text is, exactly, if there is one.
def Spelling.Open.readKnown (spelling: Spelling.Open a) (text: Text): Option a :=
  spelling.known.find (x => spelling.word x == text)

--| The value that the text means: the known one whose word it is, or the
--| other constructor holding the text.
def Spelling.Open.read (spelling: Spelling.Open a) (text: Text): a :=
  (spelling.readKnown text).getOrElse (spelling.other text)

--| What is read from a text has that text as its word: no word is lost,
--| known or not.
theorem Spelling.Open.wordOfRead ∀ (spelling: Spelling.Open a) (text: Text):
    spelling.word (spelling.read text) = text :=
  match found: spelling.readKnown text with
    | Some x => List.findKey spelling.known spelling.word text x found
    | None => spelling.kept text

--| A value that was read from a text is read back from its word.
theorem Spelling.Open.readBack ∀ (spelling: Spelling.Open a) (text: Text):
    spelling.read (spelling.word (spelling.read text)) = spelling.read text :=
  rewrite spelling.wordOfRead text

--| A known value is read back from its word.
theorem Spelling.Open.readBackKnown ∀ (spelling: Spelling.Open a) (x: a)
    (member: x ∈ spelling.known):
    spelling.read (spelling.word x) = x :=
  rewrite spelling.back x (spelling.listed x member)

--| The text that a column holds for a value: its word. A value that isn't
--| read back from its word, `Other "pending"`, has U+0000 before it, which
--| makes it a text of its own that no database can hold.
def Spelling.Open.columnText (spelling: Spelling.Open a) (x: a): Text :=
  let word := spelling.word x
  if !(spelling.knows x) && (Spelling.Open.isMarked word || (spelling.readKnown word).isSome) then "\u{0}" ++ word
  else word

--| The value for which a column holds the text.
def Spelling.Open.ofColumnText (spelling: Spelling.Open a) (text: Text): a := match text with
  | "\u{0}" ++ word => spelling.other word
  | _ => spelling.read text

--| A text that doesn't begin with U+0000 is read from a column as from
--| anywhere.
theorem Spelling.Open.ofColumnTextClean ∀ (spelling: Spelling.Open a) (text: Text)
    (clean: Spelling.Open.isMarked text = False):
    spelling.ofColumnText text = spelling.read text :=
  match text with
    | "\u{0}" ++ _ => (Bool.trueNotFalse clean).impossible
    | _ => byComputing

--| Every value is given back by the text that a column has for it, one that
--| holds a known word too.
theorem Spelling.Open.columnBack ∀ (spelling: Spelling.Open a) (x: a):
    spelling.ofColumnText (spelling.columnText x) = x :=
  match knows: spelling.knows x with
    | True => rewrite spelling.ofColumnTextClean (spelling.word x) (spelling.clean x knows), spelling.back x knows
    | False =>
      match marked: Spelling.Open.isMarked (spelling.word x), known: spelling.readKnown (spelling.word x) with
        | False, None =>
          rewrite spelling.ofColumnTextClean (spelling.word x) marked, known then (spelling.rest x knows).flipped
        | True, _ => (spelling.rest x knows).flipped
        | False, Some _ => (spelling.rest x knows).flipped

--| What is read from a text is held in a column as that text. So the values
--| that a column refuses are those whose text no column can hold, and those
--| that are read from no text.
theorem Spelling.Open.columnTextOfRead ∀ (spelling: Spelling.Open a) (text: Text)
    (clean: Spelling.Open.isMarked text = False):
    spelling.columnText (spelling.read text) = text :=
  match found: spelling.readKnown text with
    | Some x =>
      let member: x ∈ spelling.known := (List.findSome spelling.known (x => spelling.word x == text) x found).right
      rewrite spelling.listed x member then List.findKey spelling.known spelling.word text x found
    | None =>
      match knows: spelling.knows (spelling.other text) with
        | True => spelling.kept text
        | False => rewrite spelling.kept text, clean, found

type Spelling.Open.Tests.Colour = | Red | Blue | Named (name: Text)

def Spelling.Open.Tests.spelling: Spelling.Open Spelling.Open.Tests.Colour :=
  Spelling.Open.of
    [Spelling.Open.Tests.Colour.Red, Spelling.Open.Tests.Colour.Blue]
    (match
      | Spelling.Open.Tests.Colour.Red => "red"
      | Spelling.Open.Tests.Colour.Blue => "blue"
      | Spelling.Open.Tests.Colour.Named name => name)
    Spelling.Open.Tests.Colour.Named
    cases

test "Spelling.Open: a known word is its value, and any other is kept" :=
  let spelling := Spelling.Open.Tests.spelling
  ["red", "Red", ""].map spelling.read
    == [Spelling.Open.Tests.Colour.Red, Spelling.Open.Tests.Colour.Named "Red", Spelling.Open.Tests.Colour.Named ""]
    ∧ ["red", "Red", ""].map (text => spelling.word (spelling.read text)) == ["red", "Red", ""]
    ∧ spelling.words == ["red", "blue"]

test "Spelling.Open.columnText: a known word held by the other constructor has a text of its own" :=
  let spelling := Spelling.Open.Tests.spelling
  let values: List Spelling.Open.Tests.Colour := [
    Spelling.Open.Tests.Colour.Red,
    Spelling.Open.Tests.Colour.Named "red",
    Spelling.Open.Tests.Colour.Named "teal",
    Spelling.Open.Tests.Colour.Named "\u{0}red"
  ]
  values.map spelling.columnText == ["red", "\u{0}red", "teal", "\u{0}\u{0}red"]
    ∧ values.map (x => spelling.ofColumnText (spelling.columnText x)) == values

test "Spelling.Open.faults: a word that two values have, and one that no database can hold" :=
  Spelling.Open.faults (flag => if flag then "on" else "off") [True, False] == []
    ∧ Spelling.Open.faults ((_: Bool) => "on") [True, False]
      == ["\"on\" is the word of more than one value: give each its own, so that what is written can be read back"]
    ∧ (Spelling.Open.faults (flag => if flag then "on" else "\u{0}off") [True, False]).length == 1
