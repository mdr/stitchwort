import Described.Data (DNat, DInt, DText, DBool, DList, DCase)
import Described.Written (Bounded)
import Described.Shape (
  SNat,
  SInt,
  SCount,
  SText,
  SFormatted,
  SOpenWords,
  SBool,
  SList,
  SOption,
  SMap,
  SRecord,
  SUnion,
  SRef
)
import Described.Step (InField, AtItem, AtEntry)

--| `Described`: a description of a type, for libraries that read and write
--| values by walking their constructors and fields: a JSON codec, a settings
--| reader, a database row. A description is three things: the type's
--| `Shape` (its constructors and fields, by name), a function from a value
--| to `Data` (one first-order value any described type converts to), and a
--| function back, which may refuse. A format is ordinary library code over
--| `Shape` and `Data`: `Json.encode` is `Json.ofData shape (toData x)`.
--|
--| A description is a plain record, not an interface: there is no instance
--| of it to find, so the only way to a type's description is through a
--| format's own instance (`Json.Codec`), and a type is described only for
--| the formats its author chose.
--|
--| How each kind of type is laid out as `Data`:
--|
--| - a number, text or boolean is `DNat`, `DInt`, `DText` or `DBool`;
--| - a list is `DList` of its items;
--| - `None` is `DCase 0 []` and `Some x` is `DCase 1 [x]`;
--| - a map with text keys is `DList` of entries `DCase 0 [DText key, value]`;
--| - a record is `DCase 0` of its fields in declared order;
--| - a value of a union is `DCase index` of its constructor's fields, where
--|   `index` counts the constructors from 0 in declared order;
--| - a free-form value (`SAny`) is whatever the format puts there.

--| Any value of a described type, with its type forgotten: which constructor,
--| and its fields in declared order. The file doc says how each kind of type
--| is laid out.
type Described.Data =
  | DNat (number: Nat)
  | DInt (number: Int)
  | DText (text: Text)
  | DBool (bool: Bool)
  | DList (items: List Described.Data)
  | DCase (index: Nat) (fields: List Described.Data)

--| How a whole number is written by a format that has both numbers and
--| text. `Bounded` is a number within ±(2^53 − 1), which every reader that
--| keeps 64-bit floats holds exactly (`SafeNat`, `SafeInt`); `Digits` is a
--| number of any size, exact only for readers that keep every digit;
--| `Quoted` is a number of any size written as text. The other three are
--| written as the form they begin with, and read as a number or as text.
type Described.Written =
  | Bounded
  | Digits
  | Quoted
  | BoundedOrQuoted
  | DigitsOrQuoted
  | QuotedOrDigits

--| What the `Data` of a type looks like, with the names a format needs.
type Described.Shape =
  | SNat (written: Described.Written)
  | SInt (written: Described.Written)
  -- An `Int` of any size as a number that counts something, `unit`: "seconds since 1970". JSON Schema's name for the
  -- form, "unixtime", if it has one, is `format`.
  | SCount (unit: Text) (format: Option Text)
  | SText
  -- Text in a known form, named as JSON Schema's `format` names it: "date-time", "date".
  | SFormatted (format: Text)
  -- Text that is one of these words, and no other. `name` is the type's, where the words are its constructors'.
  | SWords (name: Option Text) (words: List Text)
  -- Text that is one of these words, or any other: a list of words that may grow.
  | SOpenWords (name: Option Text) (words: List Text)
  | SBool
  | SList (item: Described.Shape)
  | SOption (item: Described.Shape)
  -- As `item`, an option, but for its `None`: no value has it, and the description's `fromData` refuses it.
  | SNotNull (item: Described.Shape)
  -- As `item`, of which a function by hand makes the value: what it does with the free-form values in `item` isn't known.
  | SByHand (item: Described.Shape)
  -- A map to `item` from keys written as text, in the form `keys` says: any text, some words, or a number's digits.
  | SMap (keys: Described.Shape) (item: Described.Shape)
  | SRecord (name: Text) (fields: List Described.Field)
  -- `tag` is the name a format gives the entry that says which constructor a value is.
  | SUnion (name: Text) (tag: Text) (alts: List Described.Alt)
  -- The record or union called `name` that this shape is inside: how a recursive type refers to itself.
  | SRef (name: Text)
  -- A free-form value in the format's own terms, such as any JSON.
  | SAny

--| One constructor of a union: the `tag` a format writes for it, and its fields.
--|
--| One constructor may stand for every tag that no other has: its one field
--| is text, without a default, under the name of the union's own `tag`
--| entry ([`Described.Alt.keepsTag`]), and holds the tag. Its own `tag` is
--| then neither written nor read.
type Described.Alt = { tag: Text, fields: List Described.Field }

--| Whether the constructor's one field is the tag itself, under the name
--| `key` of the union's entry for it: the constructor for unknown tags.
def Described.Alt.keepsTag (alt: Described.Alt) (key: Text): Bool := match alt.fields with
  | [{ name, shape = SText, default = None }] => name == key
  | _ => False

--| Whether the constructor is the one written with `tag` under the union's
--| `key`: not one that holds the tag itself.
def Described.Alt.writtenAs (alt: Described.Alt) (key tag: Text): Bool := !(alt.keepsTag key) && alt.tag == tag

--| One field: the `name` a format writes for it, its shape, and the data to
--| use when a reader finds no such field (`None`: the field is required,
--| unless its shape is `SOption`, where a missing field is `None`).
--|
--| A mark such as `@[json]` puts the declared default's own data here if
--| reading that data gives the default back, and otherwise
--| [`Described.leftOut`] of it. A reader treats the two alike: it takes
--| the data as the field's, and makes the record's with
--| [`Described.fieldsData`].
type Described.Field = {
  name: Text,
  shape: Described.Shape,
  default: Option Described.Data := None
}

--| A type's description: what its data looks like, the way there, and the
--| way back. `fromData` gives the reason when it refuses, and where: data
--| of another shape, or a value that fails a check the type carries (a
--| `SafeNat` over its bound, a proof field that doesn't hold).
type Described (a: Type) = {
  shape: Described.Shape,
  toData: a → Described.Data,
  fromData: Described.Data → Result a Described.Refusal
}

--| The data of a field that was left out, whose default isn't read back
--| from `data`, the default's own: a hand-written codec may write two
--| values alike, and give the other one back. It fits no shape (no list has
--| both a number and a boolean among its items), so no value has it.
def Described.leftOut (data: Described.Data): Described.Data := DList [DNat 0, DBool True, data]

--| The default of an optional field that declares none, and whose codec is
--| for the whole option: `none`, the data of its `None`, since that is what
--| a key left out means. None is needed for an option's own shape
--| (`SOption`), of which every reader knows it.
def Described.noneLeftOut (shape: Described.Shape) (none: Described.Data): Option Described.Data := match shape with
  | SOption _ => None
  | _ => Some none

--| Whether the data is [`Described.leftOut`] of some data.
def Described.isLeftOut: (data: Described.Data) → Bool := matches | DList [DNat 0, DBool True, _]

--| The data of a record (`index` 0) or of a union's constructor number
--| `index`, from its fields' data in declared order, as a reader found it.
--| Where a field's is [`Described.leftOut`], the whole is in a list of one,
--| which tells the `fromData` that a mark generates to look for the fields
--| left out and give each its declared default.
def Described.fieldsData (index: Nat) (values: List Described.Data): Described.Data :=
  if values.any Described.isLeftOut then DList [DCase index values] else DCase index values

--| The refusal of data that isn't laid out as a `what`.
def Described.notA (what: Text): Result a Described.Refusal := Described.refuseRule "not the data of ${what}"

--| One step into data: a field of a record or constructor, by the name it
--| is written under; an item of a list, by its place; or an entry of a map,
--| by its key, which was read, where a field's name is the type's own.
type Described.Step =
  | InField (name: Text)
  | AtItem (index: Nat)
  | AtEntry (key: Text)

--| A reason in words, twice: `full` may quote what was read, for whoever
--| sent it or for trying something out; `shown` holds nothing of it, for a
--| log, since what was read may be a secret. The two are made together,
--| where it is still known which word is whose: with
--| [`Described.Reason.own`], [`Described.Reason.quoting`] or
--| [`Described.Reason.hidden`].
type Described.Reason = { full: Text, shown: Text }

--| A reason in the reader's own words, with nothing in it of what was read.
def Described.Reason.own (words: Text): Described.Reason := { full = words, shown = words }

--| A reason that quotes something that was read: `say` is given it for the
--| full words, and `instead` for those that are shown:
--| `Reason.quoting "ten" (found => "expected a number, found ${found}")` is
--| shown as `expected a number, found ***`.
def Described.Reason.quoting (read: Text) (instead: Text := "***") (say: Text → Text): Described.Reason :=
  { full = say read, shown = say instead }

--| A reason in words that nothing is known of, such as those of a program's
--| own check, which may quote what it was given. So none of them is shown.
def Described.Reason.hidden (words: Text): Described.Reason :=
  { full = words, shown = "refused by the type's own check" }

--| Why a description's `fromData` refuses some data, and where: the steps
--| from the data it was given to the part refused, outermost first. What a
--| mark such as `@[json]` generates gives its reasons through
--| [`Described.refuseRule`], [`Described.inField`] and [`Described.consItem`].
type Described.Refusal = {
  path: List Described.Step,
  problem: Described.Reason
}

--| The refusal of the data given itself, for the reason `problem`.
def Described.Refusal.of (problem: Described.Reason): Described.Refusal := { path = [], problem }

--| The refusal, as seen from one step further out.
def Described.Refusal.under (refusal: Described.Refusal) (step: Described.Step): Described.Refusal :=
  { refusal | path = [step, ..refusal.path] }

--| A refusal for the reason `problem`, which may quote the data: a log
--| shows none of it ([`Described.Reason.hidden`]).
def Described.refuse (problem: Text): Result a Described.Refusal :=
  Err (Described.Refusal.of (Described.Reason.hidden problem))

--| A refusal by a rule that is known without the data, `"a Weight needs 0 < grams"`.
--| A log shows it, so `rule` must quote nothing of the data.
def Described.refuseRule (rule: Text): Result a Described.Refusal :=
  Err (Described.Refusal.of (Described.Reason.own rule))

--| What reading the field `name` of a record or constructor gave: a
--| refusal inside it is under that field.
@[noReceiver]
def Described.inField (name: Text) (read: Result a Described.Refusal): Result a Described.Refusal :=
  read.mapError (.under (InField name))

--| The item at place `index` of a list's data, as read, before the items
--| after it: all of them, or the first refusal, under its place.
@[noReceiver]
def Described.consItem (index: Nat) (item: Result a Described.Refusal) (rest: Result (List a) Described.Refusal):
    Result (List a) Described.Refusal :=
  (item.mapError (.under (AtItem index))).flatMap (first => rest.map (others => [first, ..others]))

--| A list's items read from their data by `read`, the first at place
--| `index`: all of them, or the first refusal, under its place.
@[noReceiver]
def Described.readItems (read: Described.Data → Result a Described.Refusal):
    (index: Nat) → (items: List Described.Data) → Result (List a) Described.Refusal
  | _, [] => Ok []
  | index, [item, ..rest] => Described.consItem index (read item) (Described.readItems read (index + 1) rest)

--| The named records and unions a shape is inside, innermost first: what an
--| `SRef` may name.
type Described.Scope = { enclosing: List (Text, Described.Shape) }

--| The scope outside every shape.
def Described.Scope.empty: Described.Scope := { enclosing = [] }

--| The scope inside `shape`: with `shape` added, if it is a record or union.
def Described.Scope.inside (scope: Described.Scope): (shape: Described.Shape) → Described.Scope
  | SRecord name fields => { enclosing = [(name, SRecord name fields), ..scope.enclosing] }
  | SUnion name tag alts => { enclosing = [(name, SUnion name tag alts), ..scope.enclosing] }
  | SOpenWords _ _ => scope
  | SCount _ _ => scope
  | _ => scope

--| The shape itself, or for an `SRef` the nearest enclosing shape of that
--| name. An `SRef` that names nothing stays as it is.
def Described.Scope.resolve (scope: Described.Scope): (shape: Described.Shape) → Described.Shape
  | SRef name => (scope.enclosing.lookup name).getOrElse (SRef name)
  | shape => shape

--| Text is itself.
def Described.text: Described Text := {
  shape = SText,
  toData = text => DText text,
  fromData = match
    | DText text => Ok text
    | _ => Described.notA "Text"
}

--| A value that is written as text in the form `format`
--| ([`Described.Shape`]'s `SFormatted`): `write` gives the text and `read`
--| takes it back, or gives the reason it can't.
def Described.formatted (format: Text) (write: a → Text) (read: Text → Result a Described.Reason): Described a := {
  shape = SFormatted format,
  toData = value => DText (write value),
  fromData = match
    | DText text => (read text).mapError Described.Refusal.of
    | _ => Described.notA format
}

--| A boolean is itself.
def Described.bool: Described Bool := {
  shape = SBool,
  toData = bool => DBool bool,
  fromData = match
    | DBool bool => Ok bool
    | _ => Described.notA "Bool"
}

--| A `Nat` of any size, written as `written` says. `Bounded` is not for a
--| `Nat`, which has no bound: use [`Described.safeNat`].
def Described.nat (written: Described.Written): Described Nat := {
  shape = SNat written,
  toData = number => DNat number,
  fromData = match
    | DNat number => Ok number
    | _ => Described.notA "Nat"
}

--| An `Int` of any size, written as `written` says; see [`Described.nat`].
def Described.int (written: Described.Written): Described Int := {
  shape = SInt written,
  toData = number => DInt number,
  fromData = match
    | DInt number => Ok number
    | _ => Described.notA "Int"
}

--| A `SafeNat` is a bounded number. Reading checks the bound again.
def Described.safeNat: Described SafeNat := {
  shape = SNat Bounded,
  toData = number => DNat number.value,
  fromData = match
    | DNat number =>
      (SafeNat.ofNat number).toResult
        (Described.Refusal.of (Described.Reason.quoting number.toText (number => "${number} is over 9007199254740991")))
    | _ => Described.notA "SafeNat"
}

--| A `SafeInt` is a bounded number. Reading checks the bounds again.
def Described.safeInt: Described SafeInt := {
  shape = SInt Bounded,
  toData = number => DInt number.value,
  fromData = match
    | DInt number =>
      (SafeInt.ofInt number).toResult
        (Described.Refusal.of
          (Described.Reason.quoting number.toText (number => "${number} is outside ±9007199254740991")))
    | _ => Described.notA "SafeInt"
}

--| A list of described items.
def Described.list (item: Described a): Described (List a) := {
  shape = SList item.shape,
  toData = items => DList (items.map item.toData),
  fromData = match
    | DList items => Described.readItems item.fromData 0 items
    | _ => Described.notA "List"
}

--| An optional described item.
def Described.option (item: Described a): Described (Option a) := {
  shape = SOption item.shape,
  toData = match
    | None => DCase 0 []
    | Some value => DCase 1 [item.toData value],
  fromData = match
    | DCase 0 [] => Ok None
    | DCase 1 [value] => (item.fromData value).map Some
    | _ => Described.notA "Option"
}

--| One entry of a map's data.
def Described.entry (item: Described a) (keyOf: Text → Result k Text): Described.Data → Result (k, a) Described.Refusal
  | DCase 0 [DText text, data] =>
    ((keyOf text).mapError (why => Described.Refusal.of (Described.Reason.hidden why))).flatMap (key =>
      ((item.fromData data).mapError (.under (AtEntry text))).map (value => (key, value)))
  | _ => Described.notA "a Map's entry"

--| A map of described items whose keys are written as text (`keyText`) and
--| read back with `keyOf`, which may refuse; its entries are in key order.
--| Reading data with a key twice keeps the later entry. `keys` is the
--| shape of those texts.
def Described.map [auto ord: Ord k] (item: Described a) (keys: Described.Shape)
    (keyText: k → Text) (keyOf: Text → Result k Text):
    Described (Map k a) :=
  {
    shape = SMap keys item.shape,
    toData = map => DList (map.toList.map ((key, value) => DCase 0 [DText (keyText key), item.toData value])),
    fromData = match
      | DList entries => (Result.traverse entries (Described.entry item keyOf)).map .toMap
      | _ => Described.notA "Map"
  }
