import Described.Data (DNat, DInt, DText, DList, DCase)
import Described.Written (Bounded, Digits, Quoted)
import Described.Shape (SNat, SInt, SList, SOption, SMap, SRecord, SUnion, SRef, SAny)

-- The text round trip's two conditions (`Json.parseToText`), read off a
-- type's shape: `Json.shapeKeysApart` says no value of the shape is written
-- with a key twice in an object, and `Json.nestsWithin` that none nests
-- deeper than a bound. Both compute, so a type passes them by
-- `byComputing`, and its values then need no condition of their own
-- (`Json.Faithful.textReadBack`).
--
-- One thing isn't in a shape: a map's keys. A map is written with a key
-- twice if two of its keys have the same text, so that is asked of the
-- data (`Json.mapKeysApart`).

--| Whether every object written for data of this shape has different keys,
--| but for a map's own keys, which are the data's
--| ([`Json.mapKeysApart`]):
--|
--| - a record's fields, and each constructor's, are written under different
--|   names, and none of a constructor's under the union's `tag`;
--| - there is no free-form JSON (`SAny`), whose objects may hold anything.
--|
--| A type may refer to itself: a reference names a shape already asked.
def Json.shapeKeysApart: (shape: Described.Shape) → Bool
  | SList item => Json.shapeKeysApart item
  | SOption item => Json.shapeKeysApart item
  | SMap item => Json.shapeKeysApart item
  | SRecord _ fields => Json.namesApart fields && Json.fieldShapesKeysApart fields
  | SUnion _ tag alts => Json.altsKeysApart tag alts
  | SAny => False
  | _ => True

--| [`Json.shapeKeysApart`] of each field's shape.
def Json.fieldShapesKeysApart: (fields: List Described.Field) → Bool
  | [] => True
  | [{ shape, .. }, ..rest] => Json.shapeKeysApart shape && Json.fieldShapesKeysApart rest

--| [`Json.shapeKeysApart`] of each constructor, written with its tag under
--| the key `tag`.
def Json.altsKeysApart (tag: Text): (alts: List Described.Alt) → Bool
  | [] => True
  | [{ fields, .. }, ..rest] =>
    Json.unnamed tag fields && Json.namesApart fields && Json.fieldShapesKeysApart fields && Json.altsKeysApart tag rest

--| Whether arrays and objects nest at most `depth` deep in the JSON of
--| every value of this shape. A list, a map, a record and a union are each
--| one deeper than the deepest thing in them. An option adds nothing, but
--| for an option of an option, which is written in an array and adds one.
--| `False` whatever the depth for a shape that refers to itself, or that
--| holds free-form JSON: neither has a bound.
@[noReceiver]
def Json.nestsWithin (depth: Nat): (shape: Described.Shape) → Bool
  | SList item =>
    match depth with
      | Zero => False
      | Succ depth => Json.nestsWithin depth item
  | SMap item =>
    match depth with
      | Zero => False
      | Succ depth => Json.nestsWithin depth item
  | SOption item =>
    if Json.nullable item then
      match depth with
        | Zero => False
        | Succ depth => Json.nestsWithin depth item
    else Json.nestsWithin depth item
  | SRecord _ fields =>
    match depth with
      | Zero => False
      | Succ depth => Json.fieldsNestWithin depth fields
  | SUnion _ _ alts =>
    match depth with
      | Zero => False
      | Succ depth => Json.altsNestWithin depth alts
  | SRef _ => False
  | SAny => False
  | _ => True

--| [`Json.nestsWithin`] of each field's shape.
@[noReceiver]
def Json.fieldsNestWithin (depth: Nat): (fields: List Described.Field) → Bool
  | [] => True
  | [{ shape, .. }, ..rest] => Json.nestsWithin depth shape && Json.fieldsNestWithin depth rest

--| [`Json.nestsWithin`] of each constructor's fields.
@[noReceiver]
def Json.altsNestWithin (depth: Nat): (alts: List Described.Alt) → Bool
  | [] => True
  | [{ fields, .. }, ..rest] => Json.fieldsNestWithin depth fields && Json.altsNestWithin depth rest

--| Whether no map is in the shape, and no reference, which could lead to
--| one: then [`Json.mapKeysApart`] holds of any data
--| ([`Json.mapKeysApartMapless`]).
def Json.mapless: (shape: Described.Shape) → Bool
  | SList item => Json.mapless item
  | SOption item => Json.mapless item
  | SMap _ => False
  | SRecord _ fields => Json.fieldsMapless fields
  | SUnion _ _ alts => Json.altsMapless alts
  | SRef _ => False
  | _ => True

--| [`Json.mapless`] of each field's shape.
def Json.fieldsMapless: (fields: List Described.Field) → Bool
  | [] => True
  | [{ shape, .. }, ..rest] => Json.mapless shape && Json.fieldsMapless rest

--| [`Json.mapless`] of each constructor's fields.
def Json.altsMapless: (alts: List Described.Alt) → Bool
  | [] => True
  | [{ fields, .. }, ..rest] => Json.fieldsMapless fields && Json.altsMapless rest

--| The keys a map's entries are written under.
def Json.entryKeys: (entries: List Described.Data) → List Text
  | [] => []
  | [DCase 0 [DText key, _], ..rest] => [key, ..Json.entryKeys rest]
  | [_, ..rest] => Json.entryKeys rest

--| Whether every map in data of this shape has its keys written as
--| different texts. `scope` holds the shapes this one is inside. True of a
--| map whose key type writes different keys as different texts
--| ([`Json.FaithfulKey`]), as the library's do.
@[noReceiver]
def Json.mapKeysApart (scope: Described.Scope): (shape: Described.Shape) → (data: Described.Data) → Bool
  | SList item, DList items => Json.itemsMapKeysApart scope (scope.resolve item) items
  | SOption item, DCase 1 [value] => Json.mapKeysApart scope (scope.resolve item) value
  | SMap item, DList entries =>
    (Json.entryKeys entries).isDistinct && Json.entriesMapKeysApart scope (scope.resolve item) entries
  | SRecord name fields, DCase 0 values => Json.fieldsMapKeysApart (scope.inside (SRecord name fields)) fields values
  | SUnion name tag alts, DCase index values =>
    match alts.get index with
      | Some alt => Json.fieldsMapKeysApart (scope.inside (SUnion name tag alts)) alt.fields values
      | None => True
  | _, _ => True

--| [`Json.mapKeysApart`] of each of a list's items.
@[noReceiver]
def Json.itemsMapKeysApart (scope: Described.Scope) (item: Described.Shape): (items: List Described.Data) → Bool
  | [] => True
  | [value, ..rest] => Json.mapKeysApart scope item value && Json.itemsMapKeysApart scope item rest

--| [`Json.mapKeysApart`] of each of a map's values.
@[noReceiver]
def Json.entriesMapKeysApart (scope: Described.Scope) (item: Described.Shape): (entries: List Described.Data) → Bool
  | [] => True
  | [DCase 0 [DText _, value], ..rest] => Json.mapKeysApart scope item value && Json.entriesMapKeysApart scope item rest
  | [_, ..rest] => Json.entriesMapKeysApart scope item rest

--| [`Json.mapKeysApart`] of each field's value.
@[noReceiver]
def Json.fieldsMapKeysApart (scope: Described.Scope):
    (fields: List Described.Field) → (values: List Described.Data) → Bool
  | [field, ..fields], [value, ..values] =>
    Json.mapKeysApart scope (scope.resolve field.shape) value && Json.fieldsMapKeysApart scope fields values
  | _, _ => True

--| A shape with a bound on its nesting is no reference: it stands for
--| itself in any scope.
theorem Json.resolveNesting ∀ (scope: Described.Scope) (depth: Nat)
    (shape: Described.Shape) (nests: Json.nestsWithin depth shape):
    scope.resolve shape = shape :=
  match shape with
    | SRef _ => cases
    | other => byComputing

--| The JSON of data of a shape that nests within `most` is at most `most`
--| deep, whatever the data: by induction on the data, with its items,
--| entries and fields.
theorem Json.depthOfData ∀ (scope: Described.Scope) (shape: Described.Shape) (data: Described.Data)
    (most: Nat) (nests: Json.nestsWithin most shape):
    Json.depth (Json.ofData scope shape data) ≤ most :=
  match shape, data with
    | SNat Bounded | SNat Digits | SNat Quoted, DNat _ => byComputing
    | SInt Bounded | SInt Digits | SInt Quoted, DInt _ => byComputing
    | SList item, DList items =>
      match most with
        | Succ most =>
          rewrite Json.resolveNesting scope most item nests then Json.depthOfDataItems scope item items most nests
    | SOption item, DCase 1 [value] =>
      match nullable: Json.nullable item with
        | True =>
          match most with
            | Succ most => arithmetic [Json.depthOfData scope item value most nests]
        | False => rewrite Json.resolveNesting scope most item nests then Json.depthOfData scope item value most nests
    | SMap item, DList entries =>
      match most with
        | Succ most =>
          rewrite Json.resolveNesting scope most item nests then Json.depthOfDataEntries scope item entries most nests
    | SRecord name fields, DCase 0 values =>
      match most with
        | Succ most => Json.depthOfDataFields (scope.inside (SRecord name fields)) fields values most nests
    | SUnion name tag alts, DCase index values =>
      match most with
        | Succ most =>
          match got: alts.get index with
            | None => byComputing
            | Some alt =>
              Json.depthOfDataFields
                (scope.inside (SUnion name tag alts))
                alt.fields
                values
                most
                (Json.altNestsWithin most alts index alt nests got)
    | SOption _, DCase 0 [] | DCase 0 [_, .._] | DCase 1 [] | DCase 1 [_, _, .._] | DCase (Succ (Succ _)) _ =>
      byComputing
    | SRecord _ _, DCase (Succ _) _ => byComputing
    | _, _ => cases data

--| A union's constructor nests within what they all do.
theorem Json.altNestsWithin ∀ (depth: Nat) (alts: List Described.Alt) (index: Nat)
    (alt: Described.Alt) (nests: Json.altsNestWithin depth alts)
    (got: alts.get index = Some alt):
    Json.fieldsNestWithin depth alt.fields :=
  match alts, index with
    | [{ fields, .. }, ..rest], Zero => rewrite <- Option.someInjective got then nests.left
    | [{ fields, .. }, ..rest], Succ index => Json.altNestsWithin depth rest index alt nests.right got

--| [`Json.depthOfData`] for a list's items.
theorem Json.depthOfDataItems ∀ (scope: Described.Scope) (item: Described.Shape) (items: List Described.Data)
    (most: Nat) (nests: Json.nestsWithin most item):
    Json.depthOfItems (Json.ofItems scope item items) ≤ most :=
  match items with
    | [] => byComputing
    | [value, ..rest] =>
      arithmetic [Json.depthOfData scope item value most nests, Json.depthOfDataItems scope item rest most nests]

--| [`Json.depthOfData`] for a map's entries.
theorem Json.depthOfDataEntries ∀ (scope: Described.Scope) (item: Described.Shape) (entries: List Described.Data)
    (most: Nat) (nests: Json.nestsWithin most item):
    Json.depthOfFields (Json.ofEntries scope item entries) ≤ most :=
  match entries with
    | [] => byComputing
    | [DCase 0 [DText key, value], ..rest] =>
      arithmetic [Json.depthOfData scope item value most nests, Json.depthOfDataEntries scope item rest most nests]
    | [_, ..rest] => Json.depthOfDataEntries scope item rest most nests

--| [`Json.depthOfData`] for a record's or constructor's fields.
theorem Json.depthOfDataFields ∀ (scope: Described.Scope) (fields: List Described.Field) (values: List Described.Data)
    (most: Nat) (nests: Json.fieldsNestWithin most fields):
    Json.depthOfFields (Json.ofFields scope fields values) ≤ most :=
  match fields, values with
    | [{ name, shape, default }, ..fields], [value, ..values] =>
      let later := Json.depthOfDataFields scope fields values most nests.right
      let bound: Json.depth (Json.ofData scope (scope.resolve shape) value) ≤ most :=
        rewrite Json.resolveNesting scope most shape nests.left then Json.depthOfData scope shape value most nests.left
      match shape, value with
        | SOption item, DCase 0 [] =>
          match default with
            | None | Some _ => arithmetic
        | SOption item, DCase 1 [inner] =>
          match nullable: Json.nullable item with
            | True =>
              match most with
                | Succ most =>
                  let inside := Json.depthOfData scope item inner most nests.left
                  match default with
                    | None => rewrite Json.resolveNesting scope most item nests.left then arithmetic
                    | Some _ => rewrite nullable then arithmetic
            | False =>
              let inside := Json.depthOfData scope item inner most nests.left
              match default with
                | None => rewrite Json.resolveNesting scope most item nests.left then arithmetic
                | Some _ => rewrite nullable, Json.resolveNesting scope most item nests.left then arithmetic
        | _, _ => arithmetic
    | _, _ => byComputing

--| Whether every record and union that a reference may name in `scope`
--| passes [`Json.shapeKeysApart`].
def Json.scopeKeysApart (scope: Described.Scope): Prop :=
  ∀ (name: Text) => Json.shapeKeysApart (scope.resolve (SRef name))

--| A shape that passes [`Json.shapeKeysApart`] stands for one that does.
theorem Json.resolveKeysApart ∀ (scope: Described.Scope) (shape: Described.Shape)
    (known: Json.scopeKeysApart scope) (passes: Json.shapeKeysApart shape):
    Json.shapeKeysApart (scope.resolve shape) :=
  match shape with
    | SRef name => known name
    | _ => passes

--| Inside a shape that passes, so do all the shapes a reference may name.
theorem Json.insideKeysApart ∀ (scope: Described.Scope) (shape: Described.Shape)
    (known: Json.scopeKeysApart scope) (passes: Json.shapeKeysApart shape):
    Json.scopeKeysApart (scope.inside shape) :=
  match shape with
    | SRecord own _ | SUnion own _ _ => name =>
      match same: own == name with
        | True => passes
        | False => known name
    | _ => known

--| An option's value that could itself be `null` is no reference.
theorem Json.resolveNullable ∀ (scope: Described.Scope) (shape: Described.Shape) (nullable: Json.nullable shape):
    scope.resolve shape = shape :=
  match shape with | SOption _ | SAny => byComputing

--| No entry is written under a name that none of the fields has.
theorem Json.unnamedNotWritten ∀ (scope: Described.Scope) (key: Text) (fields: List Described.Field)
    (values: List Described.Data) (none: Json.unnamed key fields):
    key ∉ (Json.ofFields scope fields values).map (.fst) :=
  match fields, values with
    | [{ name, shape, default }, ..fields], [value, ..values] =>
      match e: name == key with
        | False =>
          let later := Json.unnamedNotWritten scope key fields values none
          let differs: name ≠ key := e.read
          let either: ∀ (json: Json) => key ∉ [(name, json), ..Json.ofFields scope fields values].map (.fst) := json =>
            match
              | Inl same => differs same
              | Inr more => later more
          match shape, value with
            | SOption item, DCase 0 [] =>
              match default with
                | None => later
                | Some _ => either _
            | SOption item, DCase 1 [inner] =>
              match boxed: Json.boxed { name, shape = SOption item, default } with
                | True | False => either _
            | _, _ => either _
    | _, _ => (member => member)

--| Fields with different names are written as entries with different keys.
theorem Json.fieldsWrittenApart ∀ (scope: Described.Scope) (fields: List Described.Field)
    (values: List Described.Data) (apart: Json.namesApart fields):
    List.Distinct ((Json.ofFields scope fields values).map (.fst)) :=
  match fields, values with
    | [{ name, shape, default }, ..fields], [value, ..values] =>
      let later := Json.fieldsWrittenApart scope fields values apart.right
      let fresh := Json.unnamedNotWritten scope name fields values apart.left
      match shape, value with
        | SOption item, DCase 0 [] =>
          match default with
            | None => later
            | Some _ => (fresh, later)
        | SOption item, DCase 1 [inner] =>
          match boxed: Json.boxed { name, shape = SOption item, default } with
            | True | False => (fresh, later)
        | _, _ => (fresh, later)
    | _, _ => Trivial

--| A map's entries are written under the keys of its data.
theorem Json.entriesWrittenKeys ∀ (scope: Described.Scope) (item: Described.Shape) (entries: List Described.Data):
    (Json.ofEntries scope item entries).map (.fst) = Json.entryKeys entries :=
  match entries with
    | [] => byComputing
    | [DCase 0 [DText key, value], ..rest] => rewrite Json.entriesWrittenKeys scope item rest
    | [_, ..rest] => Json.entriesWrittenKeys scope item rest

--| A union's constructor passes when they all do.
theorem Json.altKeysApart ∀ (tag: Text) (alts: List Described.Alt) (index: Nat)
    (alt: Described.Alt) (passes: Json.altsKeysApart tag alts)
    (got: alts.get index = Some alt):
    Json.unnamed tag alt.fields ∧ Json.namesApart alt.fields ∧ Json.fieldShapesKeysApart alt.fields :=
  match alts, index with
    | [{ fields, .. }, ..rest], Zero =>
      let (untagged, names, shapes, _) := passes
      rewrite <- Option.someInjective got then (untagged, names, shapes)
    | [{ fields, .. }, ..rest], Succ index =>
      let (_, _, _, others) := passes
      Json.altKeysApart tag rest index alt others got

--| No object in the JSON of data has a key twice, at any depth, if the
--| shape passes [`Json.shapeKeysApart`] and the data's maps
--| [`Json.mapKeysApart`]: by induction on the data, with its items,
--| entries and fields.
theorem Json.keysApartOfData ∀ (scope: Described.Scope) (shape: Described.Shape) (data: Described.Data)
    (known: Json.scopeKeysApart scope) (passes: Json.shapeKeysApart shape) (maps: Json.mapKeysApart scope shape data):
    Json.keysApart (Json.ofData scope shape data) :=
  match shape, data with
    | SNat Bounded | SNat Digits | SNat Quoted, DNat _ => byComputing
    | SInt Bounded | SInt Digits | SInt Quoted, DInt _ => byComputing
    | SList item, DList items =>
      Json.keysApartOfDataItems scope
        (scope.resolve item)
        items
        known
        (Json.resolveKeysApart scope item known passes)
        maps
    | SOption item, DCase 1 [value] =>
      match nullable: Json.nullable item with
        | True =>
          rewrite Json.resolveNullable scope item nullable at maps then
            rewrite Json.keysApartOfData scope item value known passes maps
        | False =>
          Json.keysApartOfData scope
            (scope.resolve item)
            value
            known
            (Json.resolveKeysApart scope item known passes)
            maps
    | SMap item, DList entries =>
      rewrite Json.entriesWrittenKeys scope (scope.resolve item) entries, maps.left then
        Json.keysApartOfDataEntries scope
          (scope.resolve item)
          entries
          known
          (Json.resolveKeysApart scope item known passes)
          maps.right
    | SRecord name fields, DCase 0 values =>
      let inside := scope.inside (SRecord name fields)
      rewrite (List.isDistinctIff _).backward (Json.fieldsWrittenApart inside fields values passes.left) then
        Json.keysApartOfDataFields inside fields values
          (Json.insideKeysApart scope (SRecord name fields) known passes)
          passes.right
          maps
    | SUnion name tag alts, DCase index values =>
      match got: alts.get index with
        | None => byComputing
        | Some alt =>
          let inside := scope.inside (SUnion name tag alts)
          let (untagged, names, shapes) := Json.altKeysApart tag alts index alt passes got
          let distinct: List.Distinct [tag, ..(Json.ofFields inside alt.fields values).map (.fst)] := (
            Json.unnamedNotWritten inside tag alt.fields values untagged,
            Json.fieldsWrittenApart inside alt.fields values names
          )
          rewrite (List.isDistinctIff [tag, ..(Json.ofFields inside alt.fields values).map (.fst)]).backward
                  distinct then
            Json.keysApartOfDataFields inside alt.fields values
              (Json.insideKeysApart scope (SUnion name tag alts) known passes)
              shapes
              maps
    | SOption _, DCase 0 [] | DCase 0 [_, .._] | DCase 1 [] | DCase 1 [_, _, .._] | DCase (Succ (Succ _)) _ =>
      byComputing
    | SRecord _ _, DCase (Succ _) _ => byComputing
    | _, _ => cases data

--| [`Json.keysApartOfData`] for a list's items.
theorem Json.keysApartOfDataItems ∀ (scope: Described.Scope) (item: Described.Shape) (items: List Described.Data)
    (known: Json.scopeKeysApart scope)
    (passes: Json.shapeKeysApart item) (maps: Json.itemsMapKeysApart scope item items):
    Json.itemsKeysApart (Json.ofItems scope item items) :=
  match items with
    | [] => byComputing
    | [value, ..rest] => (
      Json.keysApartOfData scope item value known passes maps.left,
      Json.keysApartOfDataItems scope item rest known passes maps.right
    )

--| [`Json.keysApartOfData`] for a map's entries.
theorem Json.keysApartOfDataEntries ∀ (scope: Described.Scope) (item: Described.Shape) (entries: List Described.Data)
    (known: Json.scopeKeysApart scope)
    (passes: Json.shapeKeysApart item) (maps: Json.entriesMapKeysApart scope item entries):
    Json.fieldsKeysApart (Json.ofEntries scope item entries) :=
  match entries with
    | [] => byComputing
    | [DCase 0 [DText key, value], ..rest] => (
      Json.keysApartOfData scope item value known passes maps.left,
      Json.keysApartOfDataEntries scope item rest known passes maps.right
    )
    | [_, ..rest] => Json.keysApartOfDataEntries scope item rest known passes maps

--| [`Json.keysApartOfData`] for a record's or constructor's fields.
theorem Json.keysApartOfDataFields ∀ (scope: Described.Scope) (fields: List Described.Field)
    (values: List Described.Data) (known: Json.scopeKeysApart scope)
    (passes: Json.fieldShapesKeysApart fields) (maps: Json.fieldsMapKeysApart scope fields values):
    Json.fieldsKeysApart (Json.ofFields scope fields values) :=
  match fields, values with
    | [{ name, shape, default }, ..fields], [value, ..values] =>
      let later := Json.keysApartOfDataFields scope fields values known passes.right maps.right
      match shape, value with
        | SOption item, DCase 0 [] =>
          match default with
            | None | Some _ => later
        | SOption item, DCase 1 [inner] =>
          let whole :=
            Json.keysApartOfData scope
              (scope.resolve item)
              inner
              known
              (Json.resolveKeysApart scope item known passes.left)
              maps.left
          match boxed: Json.boxed { name, shape = SOption item, default } with
            | False => (whole, later)
            | True =>
              match default with
                | Some _ => rewrite Json.resolveNullable scope item boxed at whole then (rewrite whole, later)
        | _, _ => (
          Json.keysApartOfData scope
            (scope.resolve shape)
            value
            known
            (Json.resolveKeysApart scope shape known passes.left)
            maps.left,
          later
        )
    | _, _ => byComputing

--| Data of a shape with no map in it has no map whose keys clash.
theorem Json.mapKeysApartMapless ∀ (scope: Described.Scope) (shape: Described.Shape)
    (data: Described.Data) (mapless: Json.mapless shape):
    Json.mapKeysApart scope shape data :=
  match shape, data with
    | SList item, DList items =>
      rewrite Json.resolveMapless scope item mapless then Json.itemsMapless scope item items mapless
    | SOption item, DCase 1 [value] =>
      rewrite Json.resolveMapless scope item mapless then Json.mapKeysApartMapless scope item value mapless
    | SRecord name fields, DCase 0 values =>
      Json.fieldsDataMapless (scope.inside (SRecord name fields)) fields values mapless
    | SUnion name tag alts, DCase index values =>
      match got: alts.get index with
        | None => byComputing
        | Some alt =>
          Json.fieldsDataMapless
            (scope.inside (SUnion name tag alts))
            alt.fields
            values
            (Json.altMapless alts index alt mapless got)
    | SOption _, DCase 0 [] | DCase 0 [_, .._] | DCase 1 [] | DCase 1 [_, _, .._] | DCase (Succ (Succ _)) _ =>
      byComputing
    | SRecord _ _, DCase (Succ _) _ => byComputing
    | _, _ => cases data

--| A shape with no map or reference in it stands for itself in any scope.
theorem Json.resolveMapless ∀ (scope: Described.Scope) (shape: Described.Shape) (mapless: Json.mapless shape):
    scope.resolve shape = shape :=
  match shape with
    | SRef _ => cases
    | other => byComputing

--| A union's constructor has no map in it when none of them does.
theorem Json.altMapless ∀ (alts: List Described.Alt) (index: Nat) (alt: Described.Alt) (mapless: Json.altsMapless alts)
    (got: alts.get index = Some alt):
    Json.fieldsMapless alt.fields :=
  match alts, index with
    | [{ fields, .. }, ..rest], Zero => rewrite <- Option.someInjective got then mapless.left
    | [{ fields, .. }, ..rest], Succ index => Json.altMapless rest index alt mapless.right got

--| [`Json.mapKeysApartMapless`] for a list's items.
theorem Json.itemsMapless ∀ (scope: Described.Scope) (item: Described.Shape)
    (items: List Described.Data) (mapless: Json.mapless item):
    Json.itemsMapKeysApart scope item items :=
  match items with
    | [] => byComputing
    | [value, ..rest] => (Json.mapKeysApartMapless scope item value mapless, Json.itemsMapless scope item rest mapless)

--| [`Json.mapKeysApartMapless`] for a record's or constructor's fields.
theorem Json.fieldsDataMapless ∀ (scope: Described.Scope) (fields: List Described.Field)
    (values: List Described.Data) (mapless: Json.fieldsMapless fields):
    Json.fieldsMapKeysApart scope fields values :=
  match fields, values with
    | [{ name, shape, default }, ..fields], [value, ..values] =>
      rewrite Json.resolveMapless scope shape mapless.left then
        (
          Json.mapKeysApartMapless scope shape value mapless.left,
          Json.fieldsDataMapless scope fields values mapless.right
        )
    | _, _ => byComputing
