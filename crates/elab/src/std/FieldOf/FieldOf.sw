import Described.Shape (SRecord)

--| `FieldOf r a`: a field of the record `r` that holds an `a`, as a value: its
--| name, how to read it and how to replace it. A library asks for one where
--| it needs to know *which* field as well as what it holds: a database's
--| column, a form's input, the place of a problem in a request.
--|
--| A field is written as a section, not built from parts. Where a
--| `FieldOf r a` is expected, the getter section `.owner` is the field, and
--| `.weight.grams` is a field of a field:
--|
--|   import Std (FieldOf)
--|
--|   type Weight = { grams: Nat }
--|   type Parcel = { owner: Text, weight: Weight }
--|
--|   def heading (field: FieldOf Parcel a): Text := field.at
--|
--|   def lighter (parcel: Parcel): Parcel := (.weight.grams: FieldOf Parcel Nat).put parcel 0
--|
--|   test "a field knows its name" := heading (.owner) == "owner" ∧ heading (.weight.grams) == "weight.grams"
--|
--|   test "and reads and replaces it" :=
--|     (lighter { owner = "ada", weight = { grams = 1200 } }).weight.grams == 0
--|
--| Written as a section, the name can't be misspelt or paired with another
--| field's getter, since both come from the one `.owner`; renaming the
--| field is an error at each use. Only a record's own field is one: a
--| function called with a dot (`.seatId`) isn't, nor is a `new` type's
--| `.value`, nor a field that a later field's type mentions.
--|
--| That holds for every `FieldOf` there is. Its parts are read like any
--| record's, and a proof computes through them (`(.owner: FieldOf Parcel
--| Text).get parcel` is `parcel.owner` by `byComputing`), but none can be
--| made or changed by hand: its last part, `genuine`, is a stamp
--| ([`FieldOf.Genuine`]) that only a section and [`FieldOf.then`] can
--| give, and whose type says which steps, getter and setter it is for.
--|
--| A `FieldOf` carries the proofs that `get` and `put` are of the same
--| field ([`FieldOf.putGet`], [`FieldOf.getPut`], [`FieldOf.putPut`]), so
--| a library's theorems about its columns need no condition on them.
-- docs/proposals/field-values.md; the rule is `crates/elab/src/field_value.rs`.

--| One step on the way to a field: its `place` among its record's fields
--| that hold data (proof fields aren't counted), from 0, and its `name` as
--| the record's declaration writes it.
type FieldOf.Step = { place: Nat, name: Text }

--| The stamp on a field value: it says that `steps`, `get` and `put` are
--| the name, the getter and the setter of one field of `r`. It is abstract,
--| and nothing a program can write makes one: the compiler stamps a field
--| written as a section (`.owner`), and [`FieldOf.then`] stamps a field of
--| a field from the stamps of its two halves. So a `FieldOf` can't be built
--| from parts, and changing its `steps`, `get` or `put` in an update is
--| refused, since no stamp for the changed parts can be given. Write the
--| field as a section instead: `.owner`, or `.weight.grams`.
abstract type FieldOf.Genuine (r: Type) (a: Type) (steps: List FieldOf.Step) (get: r → a) (put: r → a → r) =
  | Checked

--| The stamp of a field of a field, from the stamps of the two.
def FieldOf.Genuine.then [steps: List FieldOf.Step] [get: r → a] [put: r → a → r] [steps': List FieldOf.Step]
    [get': a → b] [put': a → b → a]
    (outer: FieldOf.Genuine r a steps get put)
    (inner: FieldOf.Genuine a b steps' get' put'):
    FieldOf.Genuine r b (steps ++ steps') (get' ∘ get) (record x => put record (put' (get record) x)) :=
  FieldOf.Genuine.Checked

--| A field of `r` holding an `a`: the `steps` to it, outermost first (one
--| for `.owner`, two for `.weight.grams`), how to read it, how to replace
--| it, the proofs that the two agree, and the stamp that says these are
--| one field's ([`FieldOf.Genuine`]).
type FieldOf (r: Type) (a: Type) = {
  steps: List FieldOf.Step,
  get: r → a,
  put: r → a → r,
  putGet: ∀ (record: r) (x: a) => get (put record x) = x,
  getPut: ∀ (record: r) => put record (get record) = record,
  putPut: ∀ (record: r) (x y: a) => put (put record x) y = put record y,
  genuine: FieldOf.Genuine r a steps get put
}

--| A field of a field: `outer.then inner` reads `inner` of what `outer`
--| holds. `.weight.grams` is `(.weight).then (.grams)`.
def FieldOf.then (outer: FieldOf r a) (inner: FieldOf a b): FieldOf r b := {
  steps = outer.steps ++ inner.steps,
  get = inner.get ∘ outer.get,
  put = record x => outer.put record (inner.put (outer.get record) x),
  putGet = record x =>
    calc inner.get (outer.get (outer.put record (inner.put (outer.get record) x)))
      _ = inner.get (inner.put (outer.get record) x) :=
        Eq.cong (y => inner.get y) (outer.putGet record (inner.put (outer.get record) x))
      _ = x := inner.putGet (outer.get record) x,
  getPut = record =>
    calc outer.put record (inner.put (outer.get record) (inner.get (outer.get record)))
      _ = outer.put record (outer.get record) := Eq.cong (y => outer.put record y) (inner.getPut (outer.get record))
      _ = record := outer.getPut record,
  putPut = record x y =>
    calc outer.put
      (outer.put record (inner.put (outer.get record) x))
      (inner.put (outer.get (outer.put record (inner.put (outer.get record) x))) y)
      _ = outer.put
          (outer.put record (inner.put (outer.get record) x))
          (inner.put (inner.put (outer.get record) x) y) :=
        Eq.cong
          (z => outer.put (outer.put record (inner.put (outer.get record) x)) (inner.put z y))
          (outer.putGet record (inner.put (outer.get record) x))
      _ = outer.put record (inner.put (inner.put (outer.get record) x) y) :=
        outer.putPut record (inner.put (outer.get record) x) (inner.put (inner.put (outer.get record) x) y)
      _ = outer.put record (inner.put (outer.get record) y) :=
        Eq.cong (z => outer.put record z) (inner.putPut (outer.get record) x y),
  genuine = outer.genuine.then inner.genuine
}

--| The names on the way to the field, outermost first, as the source
--| writes them: `["weight", "grams"]` for `.weight.grams`.
def FieldOf.names (field: FieldOf r a): List Text := field.steps.map .name

--| The field as the source writes it after the first dot: `weight.grams`.
def FieldOf.at (field: FieldOf r a): Text := Text.joinWith field.names "."

--| The names a format gives the steps `steps`, read from the description
--| `shape` of the record they start at, by place: `None` if the shape
--| isn't a record's, or has no field at a step's place.
def FieldOf.Step.namesIn: (steps: List FieldOf.Step) → (shape: Described.Shape) → Option (List Text)
  | [], _ => Some []
  | [step, ..rest], SRecord _ fields =>
    match fields.get step.place with
      | Some field => (FieldOf.Step.namesIn rest field.shape).map (names => [field.name, ..names])
      | None => None
  | _, _ => None

--| The names a format gives the field, outermost first, read from the
--| description `shape` of `r` by place: a field `weight` that a format
--| writes `weight_g` (`@[json.name "weight_g"]`) is `weight_g` here.
--| `None` if `shape` doesn't describe a record with these fields.
def FieldOf.namesIn (field: FieldOf r a) (shape: Described.Shape): Option (List Text) :=
  FieldOf.Step.namesIn field.steps shape
