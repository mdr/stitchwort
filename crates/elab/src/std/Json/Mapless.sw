import Described.Data (DList, DCase)
import Described.Shape (SCount, SOpenWords, SList, SOption, SNotNull, SByHand, SMap, SRecord, SUnion, SRef)

-- A map's keys are data, so whether two are written as one text can't be
-- read off a shape (`Json.mapKeysApart`). That a shape has no map can, and
-- then there is nothing to ask of the data (`Json.mapKeysApartMapless`).

--| Whether no map is in the shape. `inside` names the records and unions it
--| is inside: a reference to one of them is to a shape already asked, and
--| to any other could lead to a map, so it fails. A type's own shape is
--| asked with none, `[]`.
@[noReceiver]
def Json.mapless (inside: List Text): (shape: Described.Shape) → Bool
  | SList item => Json.mapless inside item
  | SOption item => Json.mapless inside item
  | SNotNull item => Json.mapless inside item
  | SByHand item => Json.mapless inside item
  | SMap _ _ => False
  | SRecord name fields => Json.fieldsMapless [name, ..inside] fields
  | SUnion name _ alts => Json.altsMapless [name, ..inside] alts
  | SRef name => Json.amongNames name inside
  | SOpenWords _ _ => True
  | SCount _ _ => True
  | _ => True

--| [`Json.mapless`] of each field's shape.
@[noReceiver]
def Json.fieldsMapless (inside: List Text): (fields: List Described.Field) → Bool
  | [] => True
  | [{ shape, .. }, ..rest] => Json.mapless inside shape && Json.fieldsMapless inside rest

--| [`Json.mapless`] of each constructor's fields.
@[noReceiver]
def Json.altsMapless (inside: List Text): (alts: List Described.Alt) → Bool
  | [] => True
  | [{ fields, .. }, ..rest] => Json.fieldsMapless inside fields && Json.altsMapless inside rest

--| Whether the name is one of `names`.
@[noReceiver]
def Json.amongNames (name: Text): (names: List Text) → Bool
  | [] => False
  | [first, ..rest] => first == name || Json.amongNames name rest

--| Every name of `inner` is one of `outer`.
def Json.NamesWithin (inner outer: List Text): Prop :=
  ∀ (name: Text) => Json.amongNames name inner → Json.amongNames name outer

--| One more name in front of both lists.
theorem Json.NamesWithin.cons ∀ (first: Text) (inner outer: List Text)
    (within: Json.NamesWithin inner outer):
    Json.NamesWithin [first, ..inner] [first, ..outer] :=
  name among =>
    match same: first == name with
      | True => byComputing
      | False => within name among

--| One more name in front of the outer list.
theorem Json.NamesWithin.more ∀ (first: Text) (names: List Text): Json.NamesWithin names [first, ..names] :=
  name among =>
    match same: first == name with
      | True => byComputing
      | False => among

--| A shape with no map in it has none inside more shapes either.
theorem Json.maplessWithin ∀ (inner outer: List Text)
    (within: Json.NamesWithin inner outer)
    (shape: Described.Shape) (mapless: Json.mapless inner shape):
    Json.mapless outer shape :=
  match shape with
    | SList item | SOption item | SNotNull item | SByHand item => Json.maplessWithin inner outer within item mapless
    | SMap _ _ => cases
    | SRecord name fields =>
      Json.fieldsMaplessWithin
        [name, ..inner]
        [name, ..outer]
        (Json.NamesWithin.cons name inner outer within)
        fields
        mapless
    | SUnion name _ alts =>
      Json.altsMaplessWithin
        [name, ..inner]
        [name, ..outer]
        (Json.NamesWithin.cons name inner outer within)
        alts
        mapless
    | SRef name => within name mapless
    | _ => byComputing

--| [`Json.maplessWithin`] for fields.
theorem Json.fieldsMaplessWithin ∀ (inner outer: List Text)
    (within: Json.NamesWithin inner outer)
    (fields: List Described.Field) (mapless: Json.fieldsMapless inner fields):
    Json.fieldsMapless outer fields :=
  match fields with
    | [] => byComputing
    | [{ name, shape, default }, ..rest] => (
      Json.maplessWithin inner outer within shape mapless.left,
      Json.fieldsMaplessWithin inner outer within rest mapless.right
    )

--| [`Json.maplessWithin`] for constructors.
theorem Json.altsMaplessWithin ∀ (inner outer: List Text)
    (within: Json.NamesWithin inner outer)
    (alts: List Described.Alt) (mapless: Json.altsMapless inner alts):
    Json.altsMapless outer alts :=
  match alts with
    | [] => byComputing
    | [{ tag, fields }, ..rest] => (
      Json.fieldsMaplessWithin inner outer within fields mapless.left,
      Json.altsMaplessWithin inner outer within rest mapless.right
    )

--| Whether each of the names stands, in `scope`, for a shape with no map in
--| it.
def Json.scopeMapless (inside: List Text) (scope: Described.Scope): Prop :=
  ∀ (name: Text) => Json.amongNames name inside → Json.mapless inside (scope.resolve (SRef name))

--| A shape with no map in it stands for one with none.
theorem Json.resolveMapless ∀ (inside: List Text) (scope: Described.Scope) (shape: Described.Shape)
    (known: Json.scopeMapless inside scope) (mapless: Json.mapless inside shape):
    Json.mapless inside (scope.resolve shape) :=
  match shape with
    | SRef name => known name mapless
    | _ => mapless

--| Inside a record with no map in it, its name too stands for a shape with
--| none.
theorem Json.recordScopeMapless ∀ (inside: List Text) (scope: Described.Scope) (own: Text)
    (fields: List Described.Field)
    (known: Json.scopeMapless inside scope) (mapless: Json.mapless inside (SRecord own fields)):
    Json.scopeMapless [own, ..inside] (scope.inside (SRecord own fields)) :=
  let more := Json.NamesWithin.more own inside
  name among =>
    match same: own == name with
      | True => Json.maplessWithin inside [own, ..inside] more (SRecord own fields) mapless
      | False => Json.maplessWithin inside [own, ..inside] more (scope.resolve (SRef name)) (known name among)

--| [`Json.recordScopeMapless`] for a union.
theorem Json.unionScopeMapless ∀ (inside: List Text) (scope: Described.Scope) (own tag: Text) (alts: List Described.Alt)
    (known: Json.scopeMapless inside scope) (mapless: Json.mapless inside (SUnion own tag alts)):
    Json.scopeMapless [own, ..inside] (scope.inside (SUnion own tag alts)) :=
  let more := Json.NamesWithin.more own inside
  name among =>
    match same: own == name with
      | True => Json.maplessWithin inside [own, ..inside] more (SUnion own tag alts) mapless
      | False => Json.maplessWithin inside [own, ..inside] more (scope.resolve (SRef name)) (known name among)

--| A union's constructor has no map in it when none of them does.
theorem Json.altMapless ∀ (inside: List Text) (alts: List Described.Alt) (index: Nat)
    (alt: Described.Alt) (mapless: Json.altsMapless inside alts)
    (got: alts.get index = Some alt):
    Json.fieldsMapless inside alt.fields :=
  match alts, index with
    | [{ fields, .. }, ..rest], Zero => rewrite <- Option.someInjective got then mapless.left
    | [{ fields, .. }, ..rest], Succ index => Json.altMapless inside rest index alt mapless.right got

--| Data of a shape with no map in it has no map whose keys clash, wherever
--| the shape stands.
theorem Json.mapKeysApartMapless ∀ (scope: Described.Scope) (shape: Described.Shape)
    (data: Described.Data) (mapless: Json.mapless [] shape):
    Json.mapKeysApart scope shape data :=
  Json.dataMapless [] scope shape data (name => cases) mapless

--| [`Json.mapKeysApartMapless`] inside the shapes `inside` names: by
--| induction on the data, with its items and fields.
theorem Json.dataMapless ∀ (inside: List Text) (scope: Described.Scope) (shape: Described.Shape) (data: Described.Data)
    (known: Json.scopeMapless inside scope) (mapless: Json.mapless inside shape):
    Json.mapKeysApart scope shape data :=
  match shape, data with
    | SList item, DList items =>
      Json.itemsMapless inside scope
        (scope.resolve item)
        items
        known
        (Json.resolveMapless inside scope item known mapless)
    | SOption item, DCase 1 [value] =>
      Json.dataMapless inside scope
        (scope.resolve item)
        value
        known
        (Json.resolveMapless inside scope item known mapless)
    | SNotNull item, data => Json.dataMapless inside scope item data known mapless
    | SByHand item, data => Json.dataMapless inside scope item data known mapless
    | SRecord name fields, DCase 0 values =>
      Json.fieldsDataMapless
        [name, ..inside]
        (scope.inside (SRecord name fields))
        fields
        values
        (Json.recordScopeMapless inside scope name fields known mapless)
        mapless
    | SUnion name tag alts, DCase index values =>
      match got: alts.get index with
        | None => byComputing
        | Some alt =>
          Json.fieldsDataMapless
            [name, ..inside]
            (scope.inside (SUnion name tag alts))
            alt.fields
            values
            (Json.unionScopeMapless inside scope name tag alts known mapless)
            (Json.altMapless [name, ..inside] alts index alt mapless got)
    | SOption _, DCase 0 [] | DCase 0 [_, .._] | DCase 1 [] | DCase 1 [_, _, .._] | DCase (Succ (Succ _)) _ =>
      byComputing
    | SRecord _ _, DCase (Succ _) _ => byComputing
    | _, _ => cases data

--| [`Json.dataMapless`] for a list's items.
theorem Json.itemsMapless ∀ (inside: List Text) (scope: Described.Scope) (item: Described.Shape)
    (items: List Described.Data) (known: Json.scopeMapless inside scope) (mapless: Json.mapless inside item):
    Json.itemsMapKeysApart scope item items :=
  match items with
    | [] => byComputing
    | [value, ..rest] =>
      (Json.dataMapless inside scope item value known mapless, Json.itemsMapless inside scope item rest known mapless)

--| [`Json.dataMapless`] for a record's or constructor's fields.
theorem Json.fieldsDataMapless ∀ (inside: List Text) (scope: Described.Scope) (fields: List Described.Field)
    (values: List Described.Data) (known: Json.scopeMapless inside scope) (mapless: Json.fieldsMapless inside fields):
    Json.fieldsMapKeysApart scope fields values :=
  match fields, values with
    | [{ name, shape, default }, ..fields], [value, ..values] => (
      Json.dataMapless inside scope
        (scope.resolve shape)
        value
        known
        (Json.resolveMapless inside scope shape known mapless.left),
      Json.fieldsDataMapless inside scope fields values known mapless.right
    )
    | _, _ => byComputing
