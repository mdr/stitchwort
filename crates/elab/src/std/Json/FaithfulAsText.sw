import Described.Data (DCase, DText)

-- The round trip through JSON text, for every value of a type. The text
-- reader refuses two things a JSON value may have: a key twice in one
-- object, and more nesting than `Json.maxDepth`. A type's shape rules both
-- out (`Json/FromShape.sw`), but for the keys of its maps. So
-- `Json.Faithful`, which is about JSON values, is enough for a type with no
-- map in it, and one with a map has `Json.FaithfulAsText`, which says its
-- keys are apart.

--| Whether the type's own codec is faithful: [`Json.Faithful`] for a type
--| whose codec has no name to write, as one marked `@[json]` has none.
def Json.IsFaithful (a: Type) [auto codec: Json.Codec a]: Prop := Json.Faithful a codec

--| A faithful codec that also never writes a map with two keys as the same
--| text: what [`Json.Faithful`] lacks for the JSON *text* of every value to
--| be read back ([`Json.FaithfulAsText.textReadBack`]). The JSON value of
--| such a map is read back, but the text reader refuses a key twice in one
--| object. Only a type that holds a map needs a proof of it: any other has
--| it from [`Json.Faithful.asText`].
type Json.FaithfulAsText (a: Type) (codec: Json.Codec a): Prop = {
  faithful: Json.Faithful a codec,
  keys: ∀ (scope: Described.Scope) (x: a) => Json.mapKeysApart scope codec.described.shape (codec.described.toData x)
}

--| A faithful codec of a type with no map in it is faithful as text.
--| `mapless` is `byComputing`.
theorem Json.Faithful.asText ∀ [a: Type] [auto codec: Json.Codec a]
    (faithful: Json.Faithful a codec) (mapless: Json.mapless [] codec.described.shape):
    Json.FaithfulAsText a codec :=
  {
    faithful = faithful,
    keys = (scope x => Json.mapKeysApartMapless scope codec.described.shape (codec.described.toData x) mapless)
  }

--| Outside every shape, a reference names nothing.
theorem Json.scopeKeysApartEmpty: Json.scopeKeysApart Described.Scope.empty := name => byComputing

--| No object in the JSON of a value has a key twice, if the type's shape
--| passes [`Json.shapeKeysApart`] and its codec is faithful as text.
theorem Json.FaithfulAsText.encodeKeysApart ∀ [a: Type] [auto codec: Json.Codec a]
    (asText: Json.FaithfulAsText a codec)
    (x: a) (keys: Json.shapeKeysApart (Json.shapeOf a)):
    Json.keysApart (Json.encode x) :=
  Json.keysApartOfData Described.Scope.empty
    (Json.shapeOf a)
    (Json.dataOf x)
    Json.scopeKeysApartEmpty
    keys
    (asText.keys Described.Scope.empty x)

--| The JSON of a value nests at most as deep as its type's shape does
--| ([`Json.nestsWithin`]).
theorem Json.encodeDepth ∀ [a: Type] [auto codec: Json.Codec a] (x: a)
    (most: Nat) (nests: Json.nestsWithin most (Json.shapeOf a)):
    Json.depth (Json.encode x) ≤ most :=
  Json.depthOfData Described.Scope.empty (Json.shapeOf a) (Json.dataOf x) most nests

--| Every value of a type is read back from its JSON text: encoded, written,
--| parsed and decoded, it is itself. Nothing is asked of the value: the
--| codec is faithful as text, and the type's shape passes two checks, each
--| `byComputing`. `keys` fails for a type that holds free-form `Json`, and
--| `nests` for one that holds itself, for which there is
--| [`Json.FaithfulAsText.textReadBackShallow`].
theorem Json.FaithfulAsText.textReadBack ∀ [a: Type] [auto codec: Json.Codec a]
    (asText: Json.FaithfulAsText a codec)
    (x: a) (keys: Json.shapeKeysApart (Json.shapeOf a)) (nests: Json.nestsWithin Json.maxDepth (Json.shapeOf a)):
    Json.decodeText (Json.encodeText x) = Ok x :=
  asText.faithful.decodeEncodeText x (asText.encodeKeysApart x keys) (Json.encodeDepth x Json.maxDepth nests)

--| [`Json.FaithfulAsText.textReadBack`] for a type that holds itself, whose
--| values have no bound on their nesting: the one condition left on a value
--| is that its JSON is no deeper than the reader takes.
theorem Json.FaithfulAsText.textReadBackShallow ∀ [a: Type] [auto codec: Json.Codec a]
    (asText: Json.FaithfulAsText a codec)
    (x: a) (keys: Json.shapeKeysApart (Json.shapeOf a))
    (shallow: Json.depth (Json.encode x) ≤ Json.maxDepth):
    Json.decodeText (Json.encodeText x) = Ok x :=
  asText.faithful.decodeEncodeText x (asText.encodeKeysApart x keys) shallow

--| Every value of a type with no map in it is read back from its JSON text,
--| if its codec is faithful. The three checks on the shape are each
--| `byComputing`; a type with a map has
--| [`Json.FaithfulAsText.textReadBack`].
theorem Json.Faithful.textReadBack ∀ [a: Type] [auto codec: Json.Codec a]
    (faithful: Json.Faithful a codec)
    (x: a) (mapless: Json.mapless [] (Json.shapeOf a))
    (keys: Json.shapeKeysApart (Json.shapeOf a)) (nests: Json.nestsWithin Json.maxDepth (Json.shapeOf a)):
    Json.decodeText (Json.encodeText x) = Ok x :=
  (faithful.asText mapless).textReadBack x keys nests

--| [`Json.Faithful.textReadBack`] from the
--| round trip of its JSON values alone (`back`,
--| [`Json.decodeEncode`]): the three checks on the shape are
--| `byComputing`.
theorem Json.textReadBack ∀ [a: Type] [auto codec: Json.Codec a] (x: a)
    (back: Json.decode (Json.encode x) = Ok x)
    (mapless: Json.mapless [] (Json.shapeOf a))
    (keys: Json.shapeKeysApart (Json.shapeOf a)) (nests: Json.nestsWithin Json.maxDepth (Json.shapeOf a)):
    Json.decodeText (Json.encodeText x) = Ok x :=
  let apart: Json.keysApart (Json.encode x) :=
    Json.keysApartOfData Described.Scope.empty
      (Json.shapeOf a)
      (Json.dataOf x)
      Json.scopeKeysApartEmpty
      keys
      (Json.mapKeysApartMapless Described.Scope.empty (Json.shapeOf a) (Json.dataOf x) mapless)
  Json.decodeTextOfDecode x back apart (Json.encodeDepth x Json.maxDepth nests)

--| [`Json.faithfulText`], as text.
theorem Json.faithfulTextAsText: Json.FaithfulAsText Text Text.instJsonCodec := Json.faithfulText.asText byComputing

--| [`Json.faithfulBool`], as text.
theorem Json.faithfulBoolAsText: Json.FaithfulAsText Bool Bool.instJsonCodec := Json.faithfulBool.asText byComputing

--| [`Json.faithfulSafeNat`], as text.
theorem Json.faithfulSafeNatAsText: Json.FaithfulAsText SafeNat SafeNat.instJsonCodec :=
  Json.faithfulSafeNat.asText byComputing

--| [`Json.faithfulSafeInt`], as text.
theorem Json.faithfulSafeIntAsText: Json.FaithfulAsText SafeInt SafeInt.instJsonCodec :=
  Json.faithfulSafeInt.asText byComputing

--| [`Json.faithfulDigits`], as text.
theorem Json.faithfulDigitsAsText: Json.FaithfulAsText Nat Json.digits := Json.faithfulDigits.asText byComputing

--| [`Json.faithfulQuoted`], as text.
theorem Json.faithfulQuotedAsText: Json.FaithfulAsText Nat Json.text := Json.faithfulQuoted.asText byComputing

--| [`Json.faithfulIntDigits`], as text.
theorem Json.faithfulIntDigitsAsText: Json.FaithfulAsText Int Json.intDigits :=
  Json.faithfulIntDigits.asText byComputing

--| [`Json.faithfulIntQuoted`], as text.
theorem Json.faithfulIntQuotedAsText: Json.FaithfulAsText Int Json.intText := Json.faithfulIntQuoted.asText byComputing

--| [`Json.faithfulJson`], as text.
--| Its own objects may have a key twice, which `Json.shapeKeysApart` refuses.
theorem Json.faithfulJsonAsText: Json.FaithfulAsText Json Json.instJsonCodec := Json.faithfulJson.asText byComputing

--| The maps in the data of a list's items have their keys apart when those
--| in each item's data do.
theorem Json.itemsMapKeysApartMap ∀ (scope: Described.Scope) (shape: Described.Shape) (toData: a → Described.Data)
    (xs: List a) (keys: ∀ (x: a) => Json.mapKeysApart scope shape (toData x)):
    Json.itemsMapKeysApart scope shape (xs.map toData) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => (keys x, Json.itemsMapKeysApartMap scope shape toData rest keys)

--| A list is faithful as text when its items are.
theorem Json.faithfulListAsText ∀ [a: Type] [auto codec: Json.Codec a]
    (item: Json.FaithfulAsText a codec):
    Json.FaithfulAsText (List a) List.instJsonCodec :=
  {
    faithful = Json.faithfulList item.faithful,
    keys = (scope xs =>
      rewrite Json.resolveWhole scope codec.described.shape item.faithful.whole then
        Json.itemsMapKeysApartMap scope codec.described.shape codec.described.toData xs (item.keys scope))
  }

--| An option is faithful as text when its value is.
theorem Json.faithfulOptionAsText ∀ [a: Type] [auto codec: Json.Codec a]
    (item: Json.FaithfulAsText a codec):
    Json.FaithfulAsText (Option a) Option.instJsonCodec :=
  {
    faithful = Json.faithfulOption item.faithful,
    keys = (scope option =>
      match option with
        | None => byComputing
        | Some x => rewrite Json.resolveWhole scope codec.described.shape item.faithful.whole then item.keys scope x)
  }

--| The maps inside a map's values have their keys apart when those in each
--| value's data do.
theorem Json.entriesMapKeysApartMap ∀ (scope: Described.Scope) (shape: Described.Shape) (keyText: k → Text)
    (toData: v → Described.Data) (entryData: (k, v) → Described.Data)
    (isEntry: ∀ (key: k) (value: v) => entryData (key, value) = DCase 0 [DText (keyText key), toData value])
    (entries: List (k, v)) (keys: ∀ (x: v) => Json.mapKeysApart scope shape (toData x)):
    Json.entriesMapKeysApart scope shape (entries.map entryData) :=
  match entries with
    | [] => byComputing
    | [(key, value), ..rest] =>
      rewrite isEntry key value, keys value then
        Json.entriesMapKeysApartMap scope shape keyText toData entryData isEntry rest keys

--| A map's entries are written under its keys' texts.
theorem Json.entryKeysMap ∀ (keyText: k → Text) (toData: v → Described.Data) (entryData: (k, v) → Described.Data)
    (isEntry: ∀ (key: k) (value: v) => entryData (key, value) = DCase 0 [DText (keyText key), toData value])
    (entries: List (k, v)):
    Json.entryKeys (entries.map entryData) = (entries.map Pair.fst).map keyText :=
  match entries with
    | [] => byComputing
    | [(key, value), ..rest] => rewrite isEntry key value, Json.entryKeysMap keyText toData entryData isEntry rest

--| A map is faithful as text when its values are and its keys are read back
--| from their text, since then no two are written as the same text
--| ([`Json.FaithfulKey.textsApart`]).
theorem Json.faithfulMapAsText ∀ [k v: Type] [auto ord: Ord k] [auto key: Json.Key k] [auto codec: Json.Codec v]
    (keys: Json.FaithfulKey k key)
    (item: Json.FaithfulAsText v codec):
    Json.FaithfulAsText (Map k v) Map.instJsonCodec :=
  {
    faithful = Json.faithfulMap keys item.faithful,
    keys = (scope map =>
      let entryData := (entry: (k, v)) => DCase 0 [DText (key.toText entry.fst), codec.described.toData entry.snd]
      let isEntry: ∀ (entryKey: k) (value: v) => entryData (entryKey, value)
        = DCase 0 [DText (key.toText entryKey), codec.described.toData value] :=
        entryKey value => byComputing
      let distinct: List.Distinct ((Map.keys map).map key.toText) :=
        List.distinctMap (Map.keys map) (Map.keysDistinct map) key.toText keys.textsApart
      rewrite Json.resolveWhole scope codec.described.shape item.faithful.whole,
          Json.entryKeysMap key.toText codec.described.toData entryData isEntry (Map.toList map),
          (List.isDistinctIff ((Map.keys map).map key.toText)).backward distinct then
        Json.entriesMapKeysApartMap scope codec.described.shape key.toText codec.described.toData entryData isEntry
          (Map.toList map)
          (item.keys scope))
  }
