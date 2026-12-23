import Described.Data (DNat, DInt, DText, DBool, DList, DCase)
import Described.Written (Bounded, Digits, Quoted)
import Described.Shape (SNat, SInt, SText, SBool, SList, SOption, SMap, SRecord, SUnion, SRef)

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
