import Described.Data (DNat, DInt, DText, DBool, DList, DCase)
import Described.Written (Bounded, Digits, Quoted)
import Described.Shape (SNat, SInt, SText, SBool, SList, SOption, SMap, SRecord, SUnion, SRef)
import Json.Tests.Tree (Leaf, Node)

-- Tests of `Json.fits`, the condition of the round trip (`Json.toDataOfData`,
-- `Json.decodeEncode`): the shapes it turns away are ones whose JSON is not
-- read back, and the test types' values pass it.

--| Whether the data fits the shape, outside every other shape.
def Json.Tests.fits (shape: Described.Shape) (data: Described.Data): Bool := Json.fits Described.Scope.empty shape data

--| Whether reading the JSON written for the data gives the data back.
def Json.Tests.readBack (shape: Described.Shape) (data: Described.Data): Bool :=
  Json.toData Described.Scope.empty shape (Json.ofData Described.Scope.empty shape data) == Ok data

--| Whether a value's data fits its type's shape.
def Json.Tests.valueFits [auto codec: Json.Codec a] (value: a): Bool :=
  Json.fits Described.Scope.empty codec.described.shape (codec.described.toData value)

test "Json.fits: two fields under one name are not read back" :=
  let shape := SRecord "Pair" [{ name = "a", shape = SText }, { name = "a", shape = SBool }]
  let data := DCase 0 [DText "x", DBool True]
  [Json.Tests.fits shape data, Json.Tests.readBack shape data] == [False, False]

test "Json.fits: a field under the union's tag is not read back" :=
  let shape := SUnion "Kinds" "kind" [{ tag = "A", fields = [{ name = "kind", shape = SBool }] }]
  let data := DCase 0 [DBool True]
  [Json.Tests.fits shape data, Json.Tests.readBack shape data] == [False, False]

test "Json.fits: of two constructors with one tag, only the first is read back" :=
  let shape :=
    SUnion "Twice" "tag" [{ tag = "A", fields = [] }, { tag = "A", fields = [{ name = "x", shape = SBool }] }]
  [
    Json.Tests.fits shape (DCase 0 []),
    Json.Tests.readBack shape (DCase 0 []),
    Json.Tests.fits shape (DCase 1 [DBool True]),
    Json.Tests.readBack shape (DCase 1 [DBool True])
  ]
    == [True, True, False, False]

test "Json.fits: a bounded number over 2^53 − 1 is not read back; the others are any size" :=
  [
    Json.Tests.fits (SNat Bounded) (DNat 9007199254740991),
    Json.Tests.fits (SNat Bounded) (DNat 9007199254740992),
    Json.Tests.readBack (SNat Bounded) (DNat 9007199254740992),
    Json.Tests.fits (SInt Bounded) (DInt (-9007199254740991)),
    Json.Tests.fits (SInt Bounded) (DInt (-9007199254740992)),
    Json.Tests.readBack (SInt Bounded) (DInt (-9007199254740992)),
    Json.Tests.fits (SNat Digits) (DNat 9007199254740993),
    Json.Tests.fits (SInt Quoted) (DInt (-9007199254740993))
  ]
    == [True, False, False, True, False, False, True, True]

test "Json.fits: a reference inside an option must name a record or union" :=
  let inList := Described.Scope.empty.inside (SRecord "Outer" [])
  [
    Json.fits { enclosing = [("Items", SList SBool)] } (SOption (SRef "Items")) (DCase 1 [DList [DBool True]]),
    Json.fits inList (SOption (SRef "Outer")) (DCase 1 [DCase 0 []]),
    Json.fits inList (SOption (SRef "Other")) (DCase 1 [DCase 0 []])
  ]
    == [False, True, False]

test "Json.fits: a map's entries may share a key, and are all read back" :=
  let entries := DList [DCase 0 [DText "a", DBool True], DCase 0 [DText "a", DBool False]]
  [Json.Tests.fits (SMap SBool) entries, Json.Tests.readBack (SMap SBool) entries] == [True, True]

test "Json.fits: the test types' values fit their shapes" :=
  let chain: Json.Tests.Chain := {
    value = 1,
    next = Some { Json.Tests.link 2 | maybe = Some None },
    gaps = [None, Some (Json.Tests.link 3), None],
    maybe = Some (Some "x")
  }
  Json.Tests.valueFits Json.Tests.parcel
    ∧ Json.Tests.valueFits { Json.Tests.parcel | note = None }
    ∧ Json.Tests.valueFits Json.Tests.oak
    ∧ Json.Tests.valueFits chain
    ∧ Json.Tests.valueFits [Some (Some JNull), Some None, None]
    ∧ Json.Tests.valueFits (JObject [("a", JList [JNull, Json.nat 3]), ("a", JBool True)])

--| A `Parcel` is read back from its JSON, whatever it holds: the round trip
--| for a record of a bounded number, an optional field and a field with a
--| default, from [`Json.decodeEncode`].
theorem Json.Tests.parcelDecodeEncode ∀ (parcel: Json.Tests.Parcel): Json.decode (Json.encode parcel) = Ok parcel :=
  match parcel with
    | { weight = { value, fits }, note = None, fragile } | { weight = { value, fits }, note = Some _, fragile } =>
      Json.decodeEncode parcel (rewrite fits) (rewrite SafeNat.ofNatFits value fits)

--| A `Parcel` is read back from its JSON text, whatever it holds: both of
--| the text's conditions hold by computing.
theorem Json.Tests.parcelDecodeText ∀ (parcel: Json.Tests.Parcel):
    Json.decodeText (Json.encodeText parcel) = Ok parcel :=
  match parcel with
    | { weight, note = None, fragile } | { weight, note = Some _, fragile } =>
      Json.decodeTextOfDecode parcel (Json.Tests.parcelDecodeEncode parcel) byComputing byComputing

--| A tree's data fits its shape, inside any shapes: by induction on the
--| tree, its children inside the tree's own shape, where the reference to
--| `Tree` stands for that shape again.
theorem Json.Tests.treeFits ∀ (scope: Described.Scope) (tree: Json.Tests.Tree):
    Json.fits scope (Json.shapeOf Json.Tests.Tree) tree.toData :=
  match tree with
    | Leaf { value, fits } => rewrite fits
    | Node label children => rewrite Json.Tests.treesFit (scope.inside (Json.shapeOf Json.Tests.Tree)) children

--| [`Json.Tests.treeFits`] for a tree's children.
theorem Json.Tests.treesFit ∀ (scope: Described.Scope) (trees: List Json.Tests.Tree):
    Json.fitsItems scope (Json.shapeOf Json.Tests.Tree) (Json.Tests.Tree.allToData trees) :=
  match trees with
    | [] => byComputing
    | [tree, ..rest] => rewrite Json.Tests.treeFits scope tree then Json.Tests.treesFit scope rest

--| A tree is read back from its data.
theorem Json.Tests.treeBack ∀ (tree: Json.Tests.Tree): Json.Tests.Tree.fromData tree.toData = Ok tree := match tree with
  | Leaf weight => rewrite SafeNat.ofNatOfValue weight
  | Node label children => rewrite Json.Tests.treesBack children

--| [`Json.Tests.treeBack`] for a tree's children.
theorem Json.Tests.treesBack ∀ (trees: List Json.Tests.Tree):
    Json.Tests.Tree.allFromData (Json.Tests.Tree.allToData trees) = Ok trees :=
  match trees with
    | [] => byComputing
    | [tree, ..rest] => rewrite Json.Tests.treeBack tree, Json.Tests.treesBack rest

--| The codec of a type that holds itself is faithful: what a mark on the
--| type would have to prove for it.
theorem Json.Tests.treeFaithful: Json.Faithful Json.Tests.Tree Json.Tests.Tree.json :=
  { whole = byComputing, fits = Json.Tests.treeFits, back = Json.Tests.treeBack }

--| A `Tree` of any size is read back from its JSON.
theorem Json.Tests.treeDecodeEncode ∀ (tree: Json.Tests.Tree): Json.decode (Json.encode tree) = Ok tree :=
  Json.Tests.treeFaithful.decodeEncode tree

--| A list of optional trees is read back from its JSON: the library's
--| lemmas for lists and options, over the tree's.
theorem Json.Tests.treesDecodeEncode ∀ (trees: List (Option Json.Tests.Tree)):
    Json.decode (Json.encode trees) = Ok trees :=
  (Json.faithfulList (Json.faithfulOption Json.Tests.treeFaithful)).decodeEncode trees

-- `Json.wholeIsByPower` proves this for every number; the test runs the
-- compiled program, whose text and number operations are native.
test "Json: a number with a fraction is whole as the power of ten says, over digits, signs and places" :=
  let sizes := [0, 1, 7, 10, 90, 100, 105, 1200, 12000, 12005, 7000000, 9007199254740991, 9007199254740992,
    90071992547409910, 90071992547409920000, 90071992547409910000, 123456789012345678901234567890000000000,
    100000000000000000000000000000000000000000]
  let numbers := sizes.flatMap (size =>
    [size.toInt, size.toInt.neg].flatMap (digits => (List.range 1 44).map (places => (digits, places))))
  numbers.all ((digits, places) =>
    Json.Number.whole { digits, exponent = places.toInt.neg } == Json.wholeByPower digits places)
