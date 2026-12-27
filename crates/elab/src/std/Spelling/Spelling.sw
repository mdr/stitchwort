--| A closed set of words, written once: which word each value of a type is
--| written as, and so which value a word means.
--|
--|   import Std (Spelling)
--|
--|   type Role = | Owner | Editor | Reader
--|
--|   def Role.spelling: Spelling Role := Spelling.of (match
--|     | Owner => "owner"
--|     | Editor => "editor"
--|     | Reader => "reader")
--|
--|   test "read" := Role.spelling.read "editor" == Some Editor ∧ Role.spelling.read "boss" == None
--|
--| [`Spelling.of`] makes one and finds by computing that no two values have
--| one word, so reading what is written gives the value back (`back`, and
--| [`Spelling.readWord`]). A constructor left out is the `match`'s own
--| error.
--|
--| Nothing is converted by itself for a type that has a spelling: each
--| form is asked for with a line.
--|
--| - [`Spelling.json`]: a JSON string, `"owner"`.
--| - [`Spelling.jsonKey`]: a key of a JSON object, for a `Map` by the type.
--| - [`Spelling.stored`] and [`Spelling.plain`]: a column of a database.
--| - [`Http.Hole.spelled`]: a segment of an address or a query parameter.
--|
--| Each refuses any other text, with the words there are.
--|
--| For words that somebody else may add to, a type with a constructor that
--| holds any other word, there is [`Spelling.Open`].
type Spelling (a: Type) = {
  word: a → Text,
  values: List a,
  back: ∀ (x: a) => values.find (y => word y == word x) = Some x
}

--| The fault that `text` is the word of two values.
def Spelling.shared (text: Text): Text :=
  "${Show.quoteText text} is the word of more than one value: give each its own, so that what is written can be read back"

--| What stops `word` from being a spelling, in words: each word that more
--| than one value has.
def Spelling.faults (word: a → Text) [auto finite: Finite a] [auto same: DecEq a]: List Text :=
  let values: List a := Finite.all
  values.filter (x => !(values.find (y => word y == word x) == Some x)) |> .map (x => Spelling.shared (word x))

--| A `word` with no [`Spelling.faults`] gives each value back from its word.
theorem Spelling.backOfApart ∀ [word: a → Text] [auto finite: Finite a] [auto same: DecEq a]
    (apart: Spelling.faults word = []) (x: a):
    (Finite.all: List a).find (y => word y == word x) = Some x :=
  match found: (Finite.all: List a).find (y => word y == word x) == Some x with
    | True => DecEq.sound found
    | False =>
      let values: List a := Finite.all
      let kept: x ∈ values.filter (x => !(values.find (y => word y == word x) == Some x)) :=
        List.memFilterIntro values _ (Finite.complete x) (rewrite found)
      let listed: Spelling.shared (word x) ∈ Spelling.faults word :=
        List.memMap _ x kept (x => Spelling.shared (word x))
      (rewrite apart at listed then listed).impossible

--| The spelling in which each value is written as `word` of it, for a type
--| with finitely many values ([`Finite`], which a type of constructors with
--| no fields has). Two values with one word are refused where it is
--| written, naming the word ([`Spelling.faults`]).
def Spelling.of (word: a → Text) [auto finite: Finite a] [auto same: DecEq a]
    [auto apart: Spelling.faults word = []]:
    Spelling a :=
  { word, values = Finite.all, back = Spelling.backOfApart apart }

--| The value whose word the text is, exactly: `"Owner"` isn't `"owner"`.
def Spelling.read (spelling: Spelling a) (text: Text): Option a := spelling.values.find (x => spelling.word x == text)

--| Every word, in the order of the type's constructors.
def Spelling.words (spelling: Spelling a): List Text := spelling.values.map spelling.word

--| Words in quotes for a message, the last after "or": `"owner", "editor"
--| or "reader"`. Of more than eight, the first eight and how many more there
--| are.
def Spelling.listed (words: List Text): Text :=
  let quoted := (words.take 8).map (word => Show.quoteText word)
  if 8 < words.length then "${quoted.joinWith ", "} or one of ${words.length - 8} more"
  else
    match quoted.reverse with
      | [] => "nothing: there are no words"
      | [only] => only
      | [last, ..before] => "${before.reverse.joinWith ", "} or ${last}"

--| A value's word is read as the value.
theorem Spelling.readWord ∀ (spelling: Spelling a) (x: a): spelling.read (spelling.word x) = Some x := spelling.back x

--| What a text is read as has that text as its word: no other text is read.
theorem Spelling.wordOfRead ∀ (spelling: Spelling a) (text: Text) (x: a)
    (reads: spelling.read text = Some x):
    spelling.word x = text :=
  List.findKey spelling.values spelling.word text x reads

test "Spelling: words are read exactly, and listed for a message" :=
  let spelling: Spelling Bool := Spelling.of (flag => if flag then "on" else "off")
  ["on", "off", "On", ""].map spelling.read == [Some True, Some False, None, None]
    ∧ spelling.words.length == 2
    ∧ [["on"], ["on", "off"], ["on", "off", "auto"]].map Spelling.listed
      == ["\"on\"", "\"on\" or \"off\"", "\"on\", \"off\" or \"auto\""]

test "Spelling.listed: at most eight words, and how many more there are" :=
  let words := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j"]
  Spelling.listed (words.take 8) == "\"a\", \"b\", \"c\", \"d\", \"e\", \"f\", \"g\" or \"h\""
    ∧ Spelling.listed words == "\"a\", \"b\", \"c\", \"d\", \"e\", \"f\", \"g\", \"h\" or one of 2 more"

test "Spelling.faults: a word that two values have" :=
  Spelling.faults (flag => if flag then "on" else "off") == []
    ∧ (Spelling.faults ((_: Bool) => "on"))
      == ["\"on\" is the word of more than one value: give each its own, so that what is written can be read back"]
