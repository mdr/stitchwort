import Described.Data (DNat, DInt, DText, DBool, DList, DCase)
import Described.Written (Bounded, Digits, Quoted, BoundedOrQuoted, DigitsOrQuoted, QuotedOrDigits)
import Described.Shape (
  SNat,
  SInt,
  SCount,
  SText,
  SFormatted,
  SWords,
  SOpenWords,
  SBool,
  SList,
  SOption,
  SNotNull,
  SByHand,
  SMap,
  SRecord,
  SUnion,
  SRef,
  SAny
)
import Json.Whole (Whole, Fraction)

-- What is written as JSON is read back: `Json.decodeEncode`, and the fact
-- about data under it, `Json.toDataOfData`. Both are about JSON values;
-- neither says anything of JSON text (`Json.toText`, `Json.parse`).
--
-- What they assume is `Json.fits`, a test, so a type's instance can be
-- checked against it value by value, or proved to pass it for every value.

--| Whether a number of this size is written as `written` says and read
--| back: one written as `Bounded` must be within 2^53 − 1, the others are any size.
def Json.withinBound: (written: Described.Written) → (size: Nat) → Bool
  | Bounded | BoundedOrQuoted, size => Nat.leq size 9007199254740991
  | _, _ => True

--| Whether none of the fields is written under the name `key`.
def Json.unnamed (key: Text) (fields: List Described.Field): Bool := !(fields.any (.name == key))

--| Whether no two of the fields are written under the same name.
def Json.namesApart: (fields: List Described.Field) → Bool
  | [] => True
  | [field, ..rest] => Json.unnamed field.name rest && Json.namesApart rest

--| Whether the shape is written as an object: a record or a union.
def Json.isObject: (shape: Described.Shape) → Bool := matches
  | SRecord _ _
  | SUnion _ _ _

--| Whether a value of this shape inside an option is written as itself and
--| never as `null`: any shape but an option or free-form JSON, where a
--| reference (`SRef`) names a record or a union in `scope`. True too of JSON
--| that a codec by hand reads, for which [`Json.asSome`] sees to it.
def Json.writtenBare (scope: Described.Scope): (shape: Described.Shape) → Bool
  | SOption _ => False
  | SNotNull _ => False
  | SAny => False
  | SByHand item => Json.ownJson (SByHand item) || Json.writtenBare scope item
  | SRef name => Json.isObject (scope.resolve (SRef name))
  | SOpenWords _ _ => True
  | SCount _ _ => True
  | _ => True

--| Whether the shape is a codec's by hand.
def Json.isByHand: (shape: Described.Shape) → Bool := matches | SByHand _

--| Whether the shape is an option.
def Json.isOption: (shape: Described.Shape) → Bool := matches | SOption _

--| Whether `data` is laid out as `shape` says, in a way that JSON keeps:
--| what [`Json.ofData`] writes for it, [`Json.toData`] reads back
--| ([`Json.toDataOfData`]). `scope` holds the shapes this one is inside.
--| `Described`'s file doc gives the layout of each shape; beyond it, this
--| asks that
--|
--| - a `Bounded` number is within ±(2^53 − 1);
--| - a record's fields, and each constructor's, are written under different
--|   names, and none under the union's `tag`;
--| - a union's constructor is the first with its tag, and the one for
--|   unknown tags holds a tag that no other constructor has;
--| - free-form JSON (`SAny`) is data that [`Json.toAny`] makes;
--| - the value of an option is written as something other than `null`,
--|   unless it is itself an option or free-form JSON: a reference (`SRef`)
--|   there names a record or a union.
--|
--| A map's keys need not differ: an object keeps every entry.
@[noReceiver]
def Json.fits (scope: Described.Scope): (shape: Described.Shape) → (data: Described.Data) → Bool
  | SNat written, DNat number => Json.withinBound written number
  | SInt written, DInt number => Json.withinBound written number.natAbs
  | SCount _ _, DInt _ => True
  | SText, DText _ => True
  | SFormatted _, DText _ => True
  | SWords _ _, DText _ => True
  | SOpenWords _ _, DText _ => True
  | SBool, DBool _ => True
  | SList item, DList items => Json.fitsItems scope (scope.resolve item) items
  | SOption _, DCase 0 [] => True
  | SOption item, DCase 1 [value] =>
    if Json.nullable item then Json.fits scope item value
    else Json.writtenBare scope item && Json.fits scope (scope.resolve item) value
  | SNotNull item, data => Json.fits scope item data
  | SByHand item, data => Json.fits scope item data
  | SMap _ item, DList entries => Json.fitsEntries scope (scope.resolve item) entries
  | SRecord name fields, DCase 0 values =>
    Json.namesApart fields && Json.fitsFields (scope.inside (SRecord name fields)) fields values
  | SUnion name tag alts, DCase index values =>
    match alts.get index with
      | Some alt =>
        if alt.keepsTag tag then Json.fitsKept tag alts index values
        else
          Json.tagAt tag alt.tag alts index
            && Json.unnamed tag alt.fields
            && Json.namesApart alt.fields
            && Json.fitsFields (scope.inside (SUnion name tag alts)) alt.fields values
      | None => False
  | SAny, data => Json.toAny (Json.ofAny data) == data
  | _, _ => False

@[noReceiver]
def Json.fitsItems (scope: Described.Scope) (item: Described.Shape): (items: List Described.Data) → Bool
  | [] => True
  | [value, ..rest] => Json.fits scope item value && Json.fitsItems scope item rest

@[noReceiver]
def Json.fitsEntries (scope: Described.Scope) (item: Described.Shape): (entries: List Described.Data) → Bool
  | [] => True
  | [DCase 0 [DText _, value], ..rest] => Json.fits scope item value && Json.fitsEntries scope item rest
  | _ => False

--| Whether each value fits its field's shape, one value for each field.
@[noReceiver]
def Json.fitsFields (scope: Described.Scope): (fields: List Described.Field) → (values: List Described.Data) → Bool
  | [], [] => True
  | [field, ..fields], [value, ..values] =>
    Json.fits scope (scope.resolve field.shape) value && Json.fitsFields scope fields values
  | _, _ => False

--| Whether the values of constructor number `index`, which holds the
--| union's tag, are one tag that is read as that constructor: one that no
--| other has.
def Json.fitsKept (key: Text) (alts: List Described.Alt) (index: Nat): (values: List Described.Data) → Bool := matches
  | [DText tag] =>
    match Json.altFor key tag alts with
      | Some (found, alt) => found == index && alt.keepsTag key
      | None => False

--| Whether the first of the constructors written with `tag`, under the
--| union's tag key `key`, is number `index`: reading the tag finds that
--| constructor.
def Json.tagAt (key tag: Text): (alts: List Described.Alt) → (index: Nat) → Bool
  | [alt, .._], Zero => alt.writtenAs key tag
  | [alt, ..rest], Succ index => !(alt.writtenAs key tag) && Json.tagAt key tag rest index
  | [], _ => False

--| A number within ±(2^53 − 1), written with no exponent, is the whole
--| number its JSON is read as.
theorem Json.wholeOfInt ∀ (digits: Int)
    (bounded: digits.natAbs ≤ 9007199254740991):
    Json.Number.whole { digits, exponent = 0 } = Whole digits :=
  match digits with
    | OfNat Zero => byComputing
    | OfNat (Succ k) | NegSucc k =>
      let power: Nat.pow 10 16 = 10000000000000000 := byComputing
      let short: (Succ k).toText.length ≤ 16 :=
        rewrite Nat.toTextLength (Succ k) then Nat.digitsLengthLe (Succ k) 16 byComputing arithmetic
      match over: (Succ k).toText.length + 0 > 16 with
        | True => arithmetic
        | False =>
          rewrite Nat.mulOne k then
            match big: Nat.leq 9007199254740991 k with
              | True => arithmetic
              | False => byComputing

--| A number with `places` digits after the point as a whole number, by the
--| power of ten: whole if `10 ^ places` divides the digits, and then their
--| quotient by it. What [`Json.Number.whole`] gives for a negative exponent
--| ([`Json.wholeIsByPower`]), where it asks the digits' text and works no
--| power out.
def Json.wholeByPower (digits: Int) (places: Nat): Json.Whole :=
  let size := digits.natAbs
  if size == 0 then Whole 0
  else if places ≥ size.toText.length then Fraction
  else if size % 10.pow places == 0 then Json.Whole.bounded digits.isNeg (size / 10.pow places)
  else Fraction

--| With a negative exponent, [`Json.Number.whole`] gives what the power of
--| ten says, for every number of digits and every number of places. The
--| digits' text, split `places` from the end, is the quotient's text and
--| the low digits ([`Nat.toTextSplitAt`]); the low digits are all `0`
--| exactly when the remainder is 0 ([`Nat.lowDigitsAllZero`]); and the
--| quotient's text reads back as the quotient ([`Text.toNatToText`]).
theorem Json.wholeIsByPower ∀ (digits: Int) (before: Nat):
    Json.Number.whole { digits, exponent = NegSucc before } = Json.wholeByPower digits (before + 1) :=
  match zero: digits.natAbs == 0 with
    | True => byComputing
    | False =>
      match short: before + 1 ≥ digits.natAbs.toText.length with
        | True => byComputing
        | False =>
          let within: before + 1 < digits.natAbs.toText.length := arithmetic
          let size := digits.natAbs
          let quotient := size / Nat.pow 10 (before + 1)
          let cut := size.toText.length - (before + 1)
          let split := Nat.toTextSplitAt (before + 1) size within
          let front: size.toText.toList.take cut = quotient.toText.toList := Eq.cong .fst split
          let back: size.toText.toList.drop cut = (Nat.lowDigits (before + 1) size).map Nat.digitChar :=
            Eq.cong .snd split
          rewrite front, back, Nat.lowDigitsAllZero (before + 1) size, Text.toNatToText quotient

--| What [`Json.Whole.bounded`] finds of a size over 0 with the sign of
--| `digits`: the number of that size and sign, within ±(2^53 − 1).
theorem Json.boundedGives ∀ (digits: Int) (size: Nat) (number: Int)
    (positive: 0 < size)
    (found: Json.Whole.bounded digits.isNeg size = Whole number):
    number.natAbs = size ∧ number.isNeg = digits.isNeg ∧ size ≤ 9007199254740991 :=
  cases

--| A number within ±(2^53 − 1) is what [`Json.Whole.bounded`] gives for its
--| sign and size.
theorem Json.boundedOf ∀ (number: Int)
    (within: number.natAbs ≤ 9007199254740991):
    Json.Whole.bounded number.isNeg number.natAbs = Whole number :=
  cases

--| If the power of ten finds a whole number, the digits are that number
--| times the power, and it is within ±(2^53 − 1).
theorem Json.wholeByPowerGives ∀ (digits number: Int) (places: Nat)
    (found: Json.wholeByPower digits places = Whole number):
    digits = number * (Nat.pow 10 places).toInt ∧ number.natAbs ≤ 9007199254740991 :=
  let power := Nat.pow 10 places
  match zero: digits.natAbs == 0 with
    | True =>
      let none: digits = 0 := Int.natAbsZero digits arithmetic
      let same: number = 0 := cases
      rewrite none, same then Both algebra byComputing
    | False =>
      match short: places ≥ digits.natAbs.toText.length with
        | False =>
          match exact: digits.natAbs % Nat.pow 10 places == 0 with
            | True =>
              let quotient := digits.natAbs / power
              let product: digits.natAbs = quotient * power := arithmetic [Nat.divModEq digits.natAbs power]
              let positive: 0 < quotient := match none: digits.natAbs / power with
                | Zero => arithmetic
                | Succ _ => arithmetic
              let (size, sign, within) := Json.boundedGives digits quotient number positive found
              let sameSign: digits.isNeg = (number * power.toInt).isNeg :=
                rewrite Int.isNegMulPos number power (Nat.powSuccPos 9 places), sign
              let sameSize: digits.natAbs = (number * power.toInt).natAbs :=
                rewrite Int.natAbsMul number power.toInt, size then product
              Both (Int.eqOfSignSize digits (number * power.toInt) sameSign sameSize) (rewrite size then within)

--| A number within ±(2^53 − 1), times a power of ten, is found whole again
--| by that power.
theorem Json.wholeByPowerOf ∀ (number: Int) (places: Nat)
    (within: number.natAbs ≤ 9007199254740991):
    Json.wholeByPower (number * (Nat.pow 10 places).toInt) places = Whole number :=
  let power := Nat.pow 10 places
  let positive: 0 < power := Nat.powSuccPos 9 places
  match zero: number.natAbs == 0 with
    | True =>
      let none: number = 0 := Int.natAbsZero number arithmetic
      rewrite none, Int.zeroMul power.toInt
    | False =>
      let size := number.natAbs * power
      let atLeast: power ≤ size := arithmetic [Nat.leMulLeft 1 number.natAbs power arithmetic]
      let digitCount: places < Nat.digitCount size :=
        Nat.powTenLt places (Nat.digitCount size) size atLeast (Nat.ltPowTenDigits size)
      let nonzero: (size == 0) = False := arithmetic
      let long: (places ≥ size.toText.length) = False := arithmetic [Nat.toTextLength size]
      let remainder: size % power = 0 := Nat.modUnique size power number.natAbs 0 positive algebra
      let quotient: size / power = number.natAbs := Nat.divUnique size power number.natAbs 0 positive algebra
      rewrite Int.natAbsMul number power.toInt,
          nonzero,
          long,
          remainder,
          quotient,
          Int.isNegMulPos number power positive then
        Json.boundedOf number within

--| A number with digits after the point is read as the whole number
--| `number` exactly when it is `number`, its digits being `number` times
--| the power of ten, and `number` is within ±(2^53 − 1). So `1200.0` is
--| read as 1200, and no number is read as another.
theorem Json.wholeWithPlacesIff ∀ (digits number: Int) (before: Nat):
    Json.Number.whole { digits, exponent = NegSucc before } = Whole number
      ↔ digits = number * (Nat.pow 10 (before + 1)).toInt ∧ number.natAbs ≤ 9007199254740991 :=
  rewrite Json.wholeIsByPower digits before then
    {
      forward = Json.wholeByPowerGives digits number (before + 1),
      backward = ((is, within) => rewrite is then Json.wholeByPowerOf number (before + 1) within)
    }

--| A `Nat` written as `written` says is read back.
theorem Json.toNatOfNat ∀ (scope: Described.Scope) (written: Described.Written)
    (number: Nat) (bounded: Json.withinBound written number):
    Json.toNat written (Json.ofData scope (SNat written) (DNat number)) = Ok (DNat number) :=
  match written with
    | Bounded => rewrite Json.wholeOfInt (OfNat number) bounded
    | Digits => byComputing
    | BoundedOrQuoted => rewrite Json.wholeOfInt (OfNat number) bounded
    | DigitsOrQuoted => byComputing
    | Quoted | QuotedOrDigits => rewrite Text.toNatToText number, DecEq.refl number.toText

--| An `Int` written as `written` says is read back.
theorem Json.toIntOfInt ∀ (scope: Described.Scope) (written: Described.Written)
    (number: Int) (bounded: Json.withinBound written number.natAbs):
    Json.toInt written (Json.ofData scope (SInt written) (DInt number)) = Ok (DInt number) :=
  match written with
    | Bounded => rewrite Json.wholeOfInt number bounded
    | Digits => byComputing
    | BoundedOrQuoted => rewrite Json.wholeOfInt number bounded
    | DigitsOrQuoted => byComputing
    | Quoted | QuotedOrDigits => rewrite Text.toIntToText number, DecEq.refl number.toText

--| A codec by hand reads JSON for itself only where its shape can't be
--| `null` ([`Json.nullable`]).
theorem Json.ownNotNullable ∀ (shape: Described.Shape) (own: Json.ownJson shape): Json.nullable shape = False :=
  match shape with
    | SByHand SAny => byComputing
    | SByHand (SByHand item) => Json.ownNotNullable (SByHand item) own

--| A value that is written bare isn't one whose JSON may be `null`.
theorem Json.bareNotNullable ∀ (scope: Described.Scope) (shape: Described.Shape) (bare: Json.writtenBare scope shape):
    Json.nullable shape = False :=
  match shape with
    | SByHand item =>
      match own: Json.ownJson (SByHand item) with
        | True => Json.ownNotNullable (SByHand item) own
        | False =>
          let inside: Json.writtenBare scope item := bare
          match item with
            | SAny => cases
            | _ => Json.bareNotNullable scope item inside
    | SOption _ | SNotNull _ | SAny => cases
    | _ => byComputing

--| A value that is written bare isn't read from `null`, unless a codec by
--| hand reads it.
theorem Json.bareNotNull ∀ (scope: Described.Scope) (shape: Described.Shape)
    (value: Described.Data) (bare: Json.writtenBare scope shape)
    (others: Json.ownJson shape = False)
    (read: Json.toData scope shape JNull = Ok value):
    False :=
  match shape with
    | SByHand item =>
      let inside: Json.writtenBare scope item := (rewrite others at bare then bare)
      match item with
        | SAny => cases
        | _ => Json.bareNotNull scope item value inside others read
    | _ => cases

--| JSON read by the shape under a codec by hand is read as `Some` of its
--| value where an option is expected, from where [`Json.asSome`] puts it.
theorem Json.toDataSomeByHand ∀ (scope: Described.Scope) (item: Described.Shape) (json: Json)
    (value: Described.Data) (bare: Json.writtenBare scope (SByHand item))
    (read: Json.toData scope item json = Ok value):
    Json.toData scope (SOption (SByHand item)) (Json.asSome (SByHand item) json) = Ok (DCase 1 [value]) :=
  let plain := Json.bareNotNullable scope (SByHand item) bare
  match own: Json.ownJson (SByHand item) with
    | True =>
      match nulls: Json.nullInLists json with
        | True => rewrite nulls, plain, own, read
        | False =>
          match json with
            | JNull => cases
            | JList [inner] => rewrite nulls, plain, own, read
            | _ => rewrite plain, read
    | False =>
      match json with
        | JNull =>
          let never := Json.bareNotNull scope (SByHand item) value bare own read
          cases
        | JList [inner] => rewrite plain, own, read
        | _ => rewrite plain, read

--| JSON read as a value of the record or union a reference names is read
--| as `Some` of it where an option of the reference is expected.
theorem Json.toDataSomeRef ∀ (scope: Described.Scope) (name: Text) (resolved: Described.Shape)
    (json: Json) (value: Described.Data)
    (same: scope.resolve (SRef name) = resolved) (object: Json.isObject resolved)
    (read: Json.toData scope resolved json = Ok value):
    Json.toData scope (SOption (SRef name)) json = Ok (DCase 1 [value]) :=
  match resolved, json with | SRecord _ _ | SUnion _ _ _, JObject entries => rewrite same, read

--| JSON read as a value that is written bare is read as `Some` of it where
--| an option is expected, from where [`Json.asSome`] puts it.
theorem Json.toDataSome ∀ (scope: Described.Scope) (item: Described.Shape) (json: Json)
    (value: Described.Data) (bare: Json.writtenBare scope item)
    (read: Json.toData scope (scope.resolve item) json = Ok value):
    Json.toData scope (SOption item) (Json.asSome item json) = Ok (DCase 1 [value]) :=
  match item, json with
    | SByHand inner, _ => Json.toDataSomeByHand scope inner json value bare read
    | SRef name, _ => Json.toDataSomeRef scope name (scope.resolve (SRef name)) json value byComputing bare read
    | _, _ => cases

--| Whether a field's value is written as no entry at all: `None`, in a
--| field with no default.
def Json.omitted (field: Described.Field) (value: Described.Data): Bool := match field.shape, value, field.default with
  | SOption _, DCase 0 [], None => True
  | _, _, _ => False

--| What [`Json.toFound`] finds in the entries written for these fields: each
--| value under its field's name, but for the fields with no entry.
def Json.foundOf: (fields: List Described.Field) → (values: List Described.Data) → List (Text, Described.Data)
  | [field, ..fields], [value, ..values] =>
    if Json.omitted field value then Json.foundOf fields values else [(field.name, value), ..Json.foundOf fields values]
  | _, _ => []

--| A field among fields with no such name is not written under the name.
theorem Json.unnamedMem ∀ (key: Text) (fields: List Described.Field)
    (field: Described.Field) (none: Json.unnamed key fields)
    (mem: field ∈ fields):
    (field.name == key) = False :=
  match fields, mem with
    | [first, ..rest], Inl same =>
      match e: first.name == key with
        | False => rewrite <- same then e
    | [first, ..rest], Inr later =>
      match e: first.name == key with
        | False => Json.unnamedMem key rest field none later

--| A name none of the fields has finds no field.
theorem Json.unnamedFind ∀ (key: Text) (fields: List Described.Field) (none: Json.unnamed key fields):
    fields.find (field => field.name == key) = None :=
  match fields with
    | [] => byComputing
    | [first, ..rest] =>
      match e: first.name == key with
        | False => Json.unnamedFind key rest none

--| Among fields with different names, a field's name finds that field.
theorem Json.findsField ∀ (all: List Described.Field) (field: Described.Field) (apart: Json.namesApart all)
    (mem: field ∈ all):
    all.find (other => other.name == field.name) = Some field :=
  match all, mem with
    | [first, ..rest], Inl same => rewrite same, DecEq.refl field.name
    | [first, ..rest], Inr later =>
      let differs := DecEq.falseFlipped field.name first.name (Json.unnamedMem first.name rest field apart.left later)
      rewrite differs then Json.findsField rest field apart.right later

--| What was found for fields holds nothing under a name none of them has.
theorem Json.lookupUnnamed ∀ (key: Text) (fields: List Described.Field)
    (values: List Described.Data) (none: Json.unnamed key fields):
    (Json.foundOf fields values).lookup key = None :=
  match fields, values with
    | [field, ..fields], [value, ..values] =>
      match e: field.name == key with
        | False =>
          match o: Json.omitted field value with
            | True => Json.lookupUnnamed key fields values none
            | False =>
              rewrite List.lookupConsOther field.name key value (Json.foundOf fields values) e then
                Json.lookupUnnamed key fields values none
    | _, _ => byComputing

--| A field whose name was found takes the value found.
theorem Json.inOrderFound ∀ (found: List (Text, Described.Data)) (field: Described.Field)
    (fields: List Described.Field) (value: Described.Data)
    (looked: found.lookup field.name = Some value):
    Json.inOrder found [field, ..fields] = (Json.inOrder found fields).map (values => [value, ..values]) :=
  rewrite looked then match r: Json.inOrder found fields with | Ok _ | Err _ => byComputing

--| A field that was written as no entry, and so not found, is read as the
--| `None` it was.
theorem Json.inOrderOmitted ∀ (found: List (Text, Described.Data)) (field: Described.Field)
    (fields: List Described.Field) (value: Described.Data) (omitted: Json.omitted field value)
    (looked: found.lookup field.name = None):
    Json.inOrder found [field, ..fields] = (Json.inOrder found fields).map (values => [value, ..values]) :=
  match field with
    | { name, shape, default } =>
      match shape, value, default with
        | SOption _, DCase 0 [], None =>
          rewrite looked then
            match r: Json.inOrder found fields with
              | Ok _ | Err _ => byComputing

--| Reading a tag finds the first constructor written with it, counted from
--| `from`.
theorem Json.altNamedAt ∀ (key tag: Text) (alts: List Described.Alt) (index from: Nat)
    (alt: Described.Alt) (first: Json.tagAt key tag alts index)
    (got: alts.get index = Some alt):
    Json.altNamed key tag from alts = Some (from + index, alt) :=
  match alts, index with
    | [head, ..rest], Zero => rewrite first, Option.someInjective got
    | [head, ..rest], Succ index =>
      match e: head.writtenAs key tag with
        | False =>
          let step: Succ from + index = from + Succ index := arithmetic
          rewrite <- step then Json.altNamedAt key tag rest index (Succ from) alt first got

--| Reading the entry of a field that is no option: its value, as read by
--| the field's shape.
theorem Json.toFoundPlain ∀ (scope: Described.Scope) (all: List Described.Field) (name: Text) (shape: Described.Shape)
    (default: Option Described.Data) (json: Json) (value: Described.Data) (more: List (Text, Json))
    (finds: all.find (other => other.name == name) = Some { name, shape, default })
    (plain: Json.isOption shape = False)
    (read: Json.toData scope (scope.resolve shape) json = Ok value):
    Json.toFound scope all [(name, json), ..more]
      = (Json.toFound scope all more).map (found => [(name, value), ..found]) :=
  match default, shape with
    | None | Some _, SOption _ => cases
    | None | Some _, SAny => rewrite finds, <- Result.okInjective read
    | _, _ => rewrite finds, read

--| Reading the `null` written for a `None` that has a default beside it.
theorem Json.toFoundNull ∀ (scope: Described.Scope) (all: List Described.Field) (name: Text) (item: Described.Shape)
    (default: Described.Data) (more: List (Text, Json))
    (finds: all.find (other => other.name == name) = Some { name, shape = SOption item, default = Some default }):
    Json.toFound scope all [(name, JNull), ..more]
      = (Json.toFound scope all more).map (found => [(name, DCase 0 []), ..found]) :=
  match item with
    | SOption _ | SNotNull _ | SAny => rewrite finds
    | SByHand inner =>
      match nullable: Json.nullable (SByHand inner) with
        | True | False => rewrite finds, nullable
    | other => rewrite finds

--| Reading the entry of an optional field that a codec by hand writes, over
--| a shape that could itself be `null` or not.
theorem Json.toFoundByHand ∀ (scope: Described.Scope) (all: List Described.Field) (name: Text) (under: Described.Shape)
    (default: Option Described.Data) (inner: Described.Data) (more: List (Text, Json))
    (finds: all.find (other => other.name == name) = Some { name, shape = SOption (SByHand under), default })
    (fits: Json.fits scope (SOption (SByHand under)) (DCase 1 [inner]))
    (read: Json.toData scope under (Json.ofData scope under inner) = Ok inner):
    Json.toFound scope all
      (if Json.boxed { name, shape = SOption (SByHand under), default } then
         [(name, JList [Json.ofData scope (SByHand under) inner]), ..more]
       else [(name, Json.asSome (SByHand under) (Json.ofData scope under inner)), ..more])
      = (Json.toFound scope all more).map (found => [(name, DCase 1 [inner]), ..found]) :=
  let kinds: Json.nullable (SByHand under) = True ∨ Json.nullable (SByHand under) = False :=
    match Json.nullable (SByHand under) with
      | True => Inl byComputing
      | False => Inr byComputing
  match kinds with
    | Inl nullable =>
      let others: Json.ownJson (SByHand under) = False := match own: Json.ownJson (SByHand under) with
        | True =>
          let never := Json.ownNotNullable (SByHand under) own
          cases
        | False => byComputing
      match default with
        | None => rewrite finds, others, nullable, read
        | Some _ => rewrite nullable, finds, nullable, read
    | Inr plain =>
      let bare: Json.writtenBare scope (SByHand under) := (rewrite plain at fits then fits).left
      let some := Json.toDataSomeByHand scope under (Json.ofData scope under inner) inner bare read
      match default with
        | None => rewrite finds, plain, some
        | Some _ => rewrite plain, finds, plain, some

--| Reading the entry of an optional field whose value could itself be
--| `null`: an option, or free-form JSON.
theorem Json.toFoundNullable ∀ (scope: Described.Scope) (all: List Described.Field) (name: Text) (item: Described.Shape)
    (default: Option Described.Data) (inner: Described.Data) (more: List (Text, Json))
    (finds: all.find (other => other.name == name) = Some { name, shape = SOption item, default })
    (nullable: Json.nullable item)
    (plain: Json.isByHand item = False)
    (read: Json.toData scope (SOption item) (Json.ofData scope (SOption item) (DCase 1 [inner]))
      = Ok (DCase 1 [inner])):
    Json.toFound scope all
      (if Json.boxed { name, shape = SOption item, default } then [(name, JList [Json.ofData scope item inner]), ..more]
       else [(name, Json.ofData scope (scope.resolve item) inner), ..more])
      = (Json.toFound scope all more).map (found => [(name, DCase 1 [inner]), ..found]) :=
  match item, default with
    | SOption _, None | Some _ => rewrite finds, read
    | SNotNull _, None | Some _ => rewrite finds, read
    | SAny, None | Some _ => rewrite finds, <- Result.okInjective read

--| Reading the entry of an optional field that holds a reference.
theorem Json.toFoundRef ∀ (scope: Described.Scope) (all: List Described.Field) (name ref: Text)
    (resolved: Described.Shape) (default: Option Described.Data) (json: Json)
    (inner: Described.Data) (more: List (Text, Json))
    (finds: all.find (other => other.name == name) = Some { name, shape = SOption (SRef ref), default })
    (same: scope.resolve (SRef ref) = resolved) (object: Json.isObject resolved)
    (read: Json.toData scope (SOption (SRef ref)) json = Ok (DCase 1 [inner])):
    Json.toFound scope all [(name, json), ..more]
      = (Json.toFound scope all more).map (found => [(name, DCase 1 [inner]), ..found]) :=
  match resolved, json, default with
    | SRecord _ _ | SUnion _ _ _, JObject entries, None | Some _ =>
      rewrite finds, same then rewrite same at read then rewrite read

--| Reading the entry of an optional field whose value is written bare.
theorem Json.toFoundBare ∀ (scope: Described.Scope) (all: List Described.Field) (name: Text) (item: Described.Shape)
    (default: Option Described.Data) (json: Json) (inner: Described.Data) (more: List (Text, Json))
    (finds: all.find (other => other.name == name) = Some { name, shape = SOption item, default })
    (bare: Json.writtenBare scope item)
    (read: Json.toData scope (SOption item) json = Ok (DCase 1 [inner])):
    Json.toFound scope all [(name, json), ..more]
      = (Json.toFound scope all more).map (found => [(name, DCase 1 [inner]), ..found]) :=
  match item, json, default with
    | SRef ref, _, _ =>
      Json.toFoundRef scope all name ref (scope.resolve (SRef ref)) default json inner more finds byComputing bare read
    | SByHand under, _, None | Some _ =>
      let plain := Json.bareNotNullable scope (SByHand under) bare
      match json with
        | JNull => cases
        | _ => rewrite plain at read then rewrite finds, plain, read
    | SText, JText _, None | Some _ => rewrite finds, <- Result.okInjective read
    | SFormatted _, JText _, None | Some _ => rewrite finds, <- Result.okInjective read
    | SWords _ _, JText _, None | Some _ => rewrite finds, <- Result.okInjective read
    | SOpenWords _ _, JText _, None | Some _ => rewrite finds, <- Result.okInjective read
    | SBool, JBool _, None | Some _ => rewrite finds, <- Result.okInjective read
    | _, JNull | JBool _ | JNumber _ | JText _ | JList _ | JObject _, None | Some _ => cases then (rewrite finds, read)

--| The object written for a constructor that holds the union's tag is read
--| as that constructor, with the tag, if no other has it.
theorem Json.keptOfData ∀ (scope: Described.Scope) (name tag: Text) (alts: List Described.Alt) (index: Nat)
    (alt: Described.Alt) (values: List Described.Data)
    (keeps: alt.keepsTag tag) (fits: Json.fitsKept tag alts index values):
    Json.toData scope
      (SUnion name tag alts)
      (JObject (Json.ofFields (scope.inside (SUnion name tag alts)) alt.fields values))
      = Ok (DCase index values) :=
  match alt, values with
    | { tag = _, fields = [{ name = key, shape = SText, default = None }] }, [DText text] =>
      match found: Json.altFor tag text alts with
        | Some (place, other) =>
          rewrite DecEq.sound keeps, List.lookupConsSame tag (JText text) [], found, fits.right, DecEq.sound fits.left

--| Reading the JSON written for data gives the data back, where the data
--| fits its shape ([`Json.fits`] lists what that asks). About JSON values:
--| the text of the JSON is not written or read here.
--|
--| By induction on the data, with the lemmas for a list's items, a map's
--| entries and a record's fields ([`Json.toFoundOfFields`], then
--| [`Json.inOrderOfFound`]) proved along with it. A reference is followed
--| only on the way to a smaller piece of data, so the shape needs no
--| measure of its own.
theorem Json.toDataOfData ∀ (scope: Described.Scope) (shape: Described.Shape)
    (data: Described.Data) (fits: Json.fits scope shape data):
    Json.toData scope shape (Json.ofData scope shape data) = Ok data :=
  match shape, data with
    | SText, DText _ => byComputing
    | SFormatted _, DText _ => byComputing
    | SWords _ _, DText _ => byComputing
    | SOpenWords _ _, DText _ => byComputing
    | SBool, DBool _ => byComputing
    | SNat written, DNat number => Json.toNatOfNat scope written number fits
    | SInt written, DInt number => Json.toIntOfInt scope written number fits
    | SCount _ _, DInt _ => byComputing
    | SList item, DList items => rewrite Json.toItemsOfItems scope (scope.resolve item) 0 items fits
    | SMap _ item, DList entries => rewrite Json.toEntriesOfEntries scope (scope.resolve item) entries fits
    | SNotNull item, data => Json.toDataOfData scope item data fits
    | SByHand item, data => Json.toDataOfData scope item data fits
    | SOption item, DCase 0 [] => byComputing
    | SOption item, DCase 1 [value] =>
      match item with
        | SOption inner => rewrite Json.toDataOfData scope (SOption inner) value fits
        | SNotNull inner => rewrite Json.toDataOfData scope (SNotNull inner) value fits
        | SAny => rewrite DecEq.sound fits
        | SByHand inner =>
          match nullable: Json.nullable (SByHand inner) with
            | True => rewrite nullable, Json.toDataOfData scope (SByHand inner) value fits
            | False =>
              Json.toDataSomeByHand scope inner
                (Json.ofData scope inner value)
                value
                fits.left
                (Json.toDataOfData scope inner value fits.right)
        | other =>
          Json.toDataSome scope item
            (Json.ofData scope (scope.resolve item) value)
            value
            fits.left
            (Json.toDataOfData scope (scope.resolve item) value fits.right)
    | SRecord name fields, DCase 0 values =>
      rewrite Json.toFoundOfFields
            (scope.inside (SRecord name fields))
            fields
            fields
            values
            fits.left
            (field mem => mem)
            fits.right,
          Json.inOrderOfFound
            (scope.inside (SRecord name fields))
            []
            fields
            values
            fits.left
            (field mem => byComputing)
            fits.right,
          Json.fieldsDataOfFits (scope.inside (SRecord name fields)) 0 fields values fits.right
    | SUnion name tag alts, DCase index values =>
      match got: alts.get index with
        | Some alt =>
          match keeps: alt.keepsTag tag with
            | True => Json.keptOfData scope name tag alts index alt values keeps fits
            | False =>
              let inside := scope.inside (SUnion name tag alts)
              let entries := Json.ofFields inside alt.fields values
              let (first, untagged, apart, fields) := fits
              rewrite List.lookupConsSame tag (JText alt.tag) entries,
                  Json.altNamedAt tag alt.tag alts index 0 alt first got,
                  keeps,
                  Json.unnamedFind tag alt.fields untagged,
                  Json.toFoundOfFields inside alt.fields alt.fields values apart (field mem => mem) fields,
                  Json.inOrderOfFound inside [] alt.fields values apart (field mem => byComputing) fields,
                  Json.fieldsDataOfFits inside index alt.fields values fields
    | SAny, data => Eq.cong Ok (DecEq.sound fits)

--| Reading the JSON written for a list's items gives the items back.
theorem Json.toItemsOfItems ∀ (scope: Described.Scope) (item: Described.Shape) (index: Nat)
    (items: List Described.Data) (fits: Json.fitsItems scope item items):
    Json.toItems scope item index (Json.ofItems scope item items) = Ok items :=
  match items with
    | [] => byComputing
    | [value, ..rest] =>
      rewrite Json.toDataOfData scope item value fits.left, Json.toItemsOfItems scope item (index + 1) rest fits.right

--| Reading the JSON written for a map's entries gives the entries back,
--| in the order written.
theorem Json.toEntriesOfEntries ∀ (scope: Described.Scope) (item: Described.Shape)
    (entries: List Described.Data) (fits: Json.fitsEntries scope item entries):
    Json.toEntries scope item (Json.ofEntries scope item entries) = Ok entries :=
  match entries with
    | [] => byComputing
    | [DCase 0 [DText key, value], ..rest] =>
      rewrite Json.toDataOfData scope item value fits.left, Json.toEntriesOfEntries scope item rest fits.right

--| The value of an option that fits, and is no option or free-form JSON
--| itself, is written bare.
theorem Json.fitsSomeBare ∀ (scope: Described.Scope) (item: Described.Shape) (inner: Described.Data)
    (plain: Json.nullable item = False) (fits: Json.fits scope (SOption item) (DCase 1 [inner])):
    Json.writtenBare scope item :=
  (rewrite plain at fits then fits).left

--| The value of an option that a codec by hand writes fits the shape under
--| it.
theorem Json.fitsSomeByHand ∀ (scope: Described.Scope) (under: Described.Shape)
    (inner: Described.Data) (fits: Json.fits scope (SOption (SByHand under)) (DCase 1 [inner])):
    Json.fits scope under inner :=
  match nullable: Json.nullable (SByHand under) with
    | True => fits
    | False => fits.right

--| Reading the entries written for some of a record's fields finds each
--| value under its field's name: by induction on the fields, each entry read
--| by the lemma for its field's kind.
theorem Json.toFoundOfFields ∀ (scope: Described.Scope) (all rest: List Described.Field)
    (values: List Described.Data) (apart: Json.namesApart all)
    (sub: rest ⊆ all) (fits: Json.fitsFields scope rest values):
    Json.toFound scope all (Json.ofFields scope rest values) = Ok (Json.foundOf rest values) :=
  match rest, values with
    | [], [] => byComputing
    | [{ name, shape, default }, ..fields], [value, ..values] =>
      let finds := Json.findsField all { name, shape, default } apart (sub { name, shape, default } (Inl byComputing))
      let later := Json.toFoundOfFields scope all fields values apart (field mem => sub field (Inr mem)) fits.right
      let entries := Json.ofFields scope fields values
      match shape with
        | SOption item =>
          let read := Json.toDataOfData scope (SOption item) value fits.left
          match value, default with
            | DCase 0 [], None => later
            | DCase 0 [], Some data => rewrite Json.toFoundNull scope all name item data entries finds, later
            | DCase 1 [inner], _ =>
              match item, default with
                | SOption _ | SNotNull _ | SAny, _ =>
                  rewrite Json.toFoundNullable scope all name item default inner entries finds byComputing byComputing
                          read,
                      later
                | SByHand under, _ =>
                  let whole := Json.fitsSomeByHand scope under inner fits.left
                  rewrite Json.toFoundByHand scope all name under default inner entries finds fits.left
                        (Json.toDataOfData scope under inner whole),
                      later
                | _, None | Some _ =>
                  rewrite Json.toFoundBare scope all name item default
                        (Json.ofData scope (scope.resolve item) inner)
                        inner
                        entries
                        finds
                        (Json.fitsSomeBare scope item inner byComputing fits.left)
                        read,
                      later
        | other =>
          rewrite Json.toFoundPlain scope all name shape default
                (Json.ofData scope (scope.resolve shape) value)
                value
                entries
                finds
                byComputing
                (Json.toDataOfData scope (scope.resolve shape) value fits.left),
              later

--| The fields' data in order, from what was found for them after `before`,
--| which holds none of their names: by induction on the fields, a value
--| that was written moving into `before`.
theorem Json.inOrderOfFound ∀ (scope: Described.Scope) (before: List (Text, Described.Data))
    (rest: List Described.Field) (values: List Described.Data) (apart: Json.namesApart rest)
    (none: ∀ (field ∈ rest) => before.lookup field.name = None) (fits: Json.fitsFields scope rest values):
    Json.inOrder (before ++ Json.foundOf rest values) rest = Ok values :=
  match rest, values with
    | [], [] => byComputing
    | [field, ..fields], [value, ..values] =>
      let nameFree: before.lookup field.name = None := none field (Inl byComputing)
      match o: Json.omitted field value with
        | True =>
          rewrite Json.inOrderOmitted
                (before ++ Json.foundOf fields values)
                field
                fields
                value
                o
                (rewrite List.lookupAppendNone before (Json.foundOf fields values) field.name nameFree then
                  Json.lookupUnnamed field.name fields values apart.left),
              Json.inOrderOfFound scope before fields values apart.right (other mem => none other (Inr mem)) fits.right
        | False =>
          let looked: (before ++ [(field.name, value), ..Json.foundOf fields values]).lookup field.name = Some value :=
            rewrite List.lookupAppendNone before
                  [(field.name, value), ..Json.foundOf fields values]
                  field.name
                  nameFree then
              List.lookupConsSame field.name value (Json.foundOf fields values)
          let regroup: (before ++ [(field.name, value)]) ++ Json.foundOf fields values
            = before ++ [(field.name, value), ..Json.foundOf fields values] :=
            List.appendAssoc before [(field.name, value)] (Json.foundOf fields values)
          rewrite Json.inOrderFound
                (before ++ [(field.name, value), ..Json.foundOf fields values])
                field
                fields
                value
                looked,
              <- regroup,
              Json.inOrderOfFound scope
                (before ++ [(field.name, value)])
                fields
                values
                apart.right
                (other mem =>
                  rewrite List.lookupAppendNone before [(field.name, value)] other.name (none other (Inr mem)),
                      List.lookupConsOther field.name other.name value []
                        (DecEq.falseFlipped other.name field.name
                          (Json.unnamedMem field.name fields other apart.left mem)))
                fits.right

--| No shape has both a number and a boolean among its data.
theorem Json.notNatAndBool ∀ (scope: Described.Scope) (shape: Described.Shape)
    (nat: Json.fits scope shape (DNat 0)) (bool: Json.fits scope shape (DBool True)):
    False :=
  match shape with | SNotNull item | SByHand item => Json.notNatAndBool scope item nat bool

--| Data that fits a shape is not that of a field left out
--| ([`Described.leftOut`]), which no shape has.
theorem Json.fitsNotLeftOut ∀ (scope: Described.Scope) (shape: Described.Shape)
    (data: Described.Data) (fits: Json.fits scope shape data):
    Described.isLeftOut data = False :=
  match left: Described.isLeftOut data with
    | False => byComputing
    | True =>
      match data with
        | DList [DNat 0, DBool True, given] =>
          match shape with
            | SNotNull item | SByHand item =>
              let never := Json.fitsNotLeftOut scope item (DList [DNat 0, DBool True, given]) fits
              cases
            | SList item =>
              let never := Json.notNatAndBool scope (scope.resolve item) fits.left fits.right.left
              cases

--| Fields whose data fits are read as they are: none was left out.
theorem Json.fieldsDataOfFits ∀ (scope: Described.Scope) (index: Nat) (fields: List Described.Field)
    (values: List Described.Data) (fits: Json.fitsFields scope fields values):
    Described.fieldsData index values = DCase index values :=
  rewrite Json.noneLeftOut scope fields values fits

--| None of the values that fit their fields is that of a field left out.
theorem Json.noneLeftOut ∀ (scope: Described.Scope) (fields: List Described.Field)
    (values: List Described.Data) (fits: Json.fitsFields scope fields values):
    values.any Described.isLeftOut = False :=
  match fields, values with
    | [], [] => byComputing
    | [field, ..fields], [value, ..values] =>
      rewrite Json.fitsNotLeftOut scope (scope.resolve field.shape) value fits.left,
          Json.noneLeftOut scope fields values fits.right

--| Decoding what was encoded gives the value back, for a value whose data
--| fits its type's shape (`fits`) and is read back as the value by the
--| type's description (`back`). Neither is promised by a `Json.Codec`
--| instance as such, which is any shape and two functions; both are closed
--| facts about one type, proved from its definition
--| (`Json.Tests.parcelDecodeEncode` is an example). About JSON values; for
--| their text, [`Json.encodeText`] and [`Json.decodeText`], see
--| [`Json.decodeTextOfDecode`].
theorem Json.decodeEncode ∀ [a: Type] [auto codec: Json.Codec a]
    (x: a) (fits: Json.fits Described.Scope.empty (Json.shapeOf a) (Json.dataOf x))
    (back: Json.valueOf (Json.dataOf x) = Ok x):
    Json.decode (Json.encode x) = Ok x :=
  rewrite Json.toDataOfData Described.Scope.empty codec.described.shape (codec.described.toData x) fits, back

--| A value written as text in a known form is read back from its JSON, if
--| `read` finds it in the text `write` gives.
theorem Json.decodeEncodeFormatted ∀ [a: Type] (format expected: Text) (write: a → Text) (read: Text → Option a) (x: a)
    (back: read (write x) = Some x):
    let codec := Json.Codec.formatted format expected write read
    Json.decode [codec := codec] (Json.encode [codec := codec] x) = Ok x :=
  rewrite back

--| A moment in the years 1 to 9999 is read back from its JSON.
theorem Json.decodeEncodeInstant ∀ (instant: Instant)
    (inRange: 1 ≤ instant.date.year ∧ instant.date.year ≤ 9999):
    Json.decode (Json.encode instant) = Ok instant :=
  Json.decodeEncodeFormatted "date-time" Json.momentForm Instant.text Instant.read instant
    (Instant.readText instant inRange)

--| A date in the years 1 to 9999 is read back from its JSON.
theorem Json.decodeEncodeDate ∀ (date: Date)
    (inRange: 1 ≤ date.year ∧ date.year ≤ 9999):
    Json.decode (Json.encode date) = Ok date :=
  Json.decodeEncodeFormatted "date" Json.dayForm Date.text Date.read date (Date.readText date inRange)

--| A value written as a count ([`Json.Codec.count`]) comes back as what its
--| count stands for, which may be another value: a count leaves out the
--| part of a unit.
theorem Json.decodeEncodeCount ∀ [a: Type] (unit: Text) (format: Option Text) (count: a → Int)
    (ofCount: Int → a) (x: a):
    let codec := Json.Codec.count unit format count ofCount
    Json.decode [codec := codec] (Json.encode [codec := codec] x) = Ok (ofCount (count x)) :=
  byComputing

--| A moment written in seconds comes back without the part of its second.
theorem Json.decodeEncodeSeconds ∀ (instant: Instant):
    Json.decode [codec := Json.seconds] (Json.encode [codec := Json.seconds] instant)
      = Ok (Instant.ofSeconds instant.toSeconds) :=
  byComputing

--| A moment on a whole second is read back from its seconds.
theorem Json.secondsReadBack ∀ (instant: Instant)
    (whole: Instant.ofSeconds instant.toSeconds = instant):
    Json.decode [codec := Json.seconds] (Json.encode [codec := Json.seconds] instant) = Ok instant :=
  rewrite Json.decodeEncodeSeconds instant, whole

--| A moment written in milliseconds comes back without the part of its
--| millisecond.
theorem Json.decodeEncodeMillis ∀ (instant: Instant):
    Json.decode [codec := Json.millis] (Json.encode [codec := Json.millis] instant)
      = Ok (Instant.ofMillis instant.toMillis) :=
  byComputing

--| A moment on a whole millisecond is read back from its milliseconds.
theorem Json.millisReadBack ∀ (instant: Instant)
    (whole: Instant.ofMillis instant.toMillis = instant):
    Json.decode [codec := Json.millis] (Json.encode [codec := Json.millis] instant) = Ok instant :=
  rewrite Json.decodeEncodeMillis instant, whole
