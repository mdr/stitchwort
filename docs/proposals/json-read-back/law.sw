-- The pilot of a read-back law with a condition (../json-read-back.md):
-- `When` for the library's `Json.Faithful`, its parts, and what a type's
-- proof looks like. Not in the library.
import Std (Bool, Date, Eq, Instant, Int, Json, List, Map, Nat, Option, Pair, Result, SafeNat, Text)
import Std.Described (Data)
import Std.Described.Data (DCase, DText, DList)

type When (a: Type) (codec: Json.Codec a) (keeps: a → Prop): Prop = {
  whole: Json.isRef codec.described.shape = False,
  fits: ∀ (scope: Std.Described.Scope) (x: a) => keeps x
    → Json.fits scope codec.described.shape (codec.described.toData x),
  back: ∀ (x: a) => keeps x → codec.described.fromData (codec.described.toData x) = Ok x
}

theorem always ∀ [a: Type] [codec: Json.Codec a]
    (faithful: Json.Faithful a codec) (keeps: a → Prop):
    When a codec keeps :=
  { whole = faithful.whole, fits = (scope x _ => faithful.fits scope x), back = (x _ => faithful.back x) }

theorem faithfulIff ∀ (a: Type) (codec: Json.Codec a): Json.Faithful a codec ↔ When a codec (_ => Unit) := {
  forward = faithful => always faithful (_ => Unit),
  backward = law => { whole = law.whole, fits = (scope x => law.fits scope x ()), back = (x => law.back x ()) }
}

theorem moment: When Instant Instant.instJsonCodec (at => at.inTextRange) := {
  whole = byComputing,
  fits = (scope x _ => byComputing),
  back = (x inRange => rewrite Instant.readText x inRange.read)
}

theorem seconds: When Instant Json.seconds (at => Instant.ofSeconds at.toSeconds = at) :=
  { whole = byComputing, fits = (scope x _ => byComputing), back = (x isWhole => rewrite isWhole) }

theorem items ∀ (scope: Std.Described.Scope) (shape: Std.Described.Shape) (toData: a → Data) (keeps: a → Prop)
    (xs: List a) (fits: ∀ (x: a) => keeps x → Json.fits scope shape (toData x)) (kept: ∀ (x: a) => x ∈ xs → keeps x):
    Json.fitsItems scope shape (xs.map toData) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite fits x (kept x (Inl byComputing)) then
        items scope shape toData keeps rest fits (y mem => kept y (Inr mem))

theorem readItems ∀ (toData: a → Data) (fromData: Data → Result a Std.Described.Refusal) (keeps: a → Prop)
    (index: Nat) (xs: List a)
    (back: ∀ (x: a) => keeps x → fromData (toData x) = Ok x) (kept: ∀ (x: a) => x ∈ xs → keeps x):
    Std.Described.readItems fromData index (xs.map toData) = Ok xs :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite back x (kept x (Inl byComputing)),
          readItems toData fromData keeps (index + 1) rest back (y mem => kept y (Inr mem))

theorem list ∀ [a: Type] [auto codec: Json.Codec a] [keeps: a → Prop]
    (item: When a codec keeps):
    When (List a) List.instJsonCodec (xs => ∀ (x: a) => x ∈ xs → keeps x) :=
  {
    whole = byComputing,
    fits = (scope xs kept =>
      rewrite Json.resolveWhole scope codec.described.shape item.whole then
        items scope codec.described.shape codec.described.toData keeps xs (item.fits scope) kept),
    back = (xs kept => readItems codec.described.toData codec.described.fromData keeps 0 xs item.back kept)
  }

theorem option ∀ [a: Type] [auto codec: Json.Codec a] [keeps: a → Prop]
    (item: When a codec keeps):
    When (Option a) Option.instJsonCodec (held => ∀ (x: a) => held = Some x → keeps x) :=
  {
    whole = byComputing,
    fits = (scope held kept =>
      match held with
        | None => byComputing
        | Some x =>
          Json.fitsSome scope codec.described.shape
            (codec.described.toData x)
            item.whole
            (item.fits scope x (kept x byComputing))),
    back = (held kept =>
      match held with
        | None => byComputing
        | Some x => rewrite item.back x (kept x byComputing))
  }

def IsWhen (a: Type) [auto codec: Json.Codec a] (keeps: a → Prop): Prop := When a codec keeps

theorem decodeEncode ∀ [a: Type] [auto codec: Json.Codec a] [keeps: a → Prop]
    (law: When a codec keeps)
    (x: a) (kept: keeps x):
    Json.decode (Json.encode x) = Ok x :=
  Json.decodeEncode x (law.fits Std.Described.Scope.empty x kept) (law.back x kept)

theorem entriesFit ∀ (scope: Std.Described.Scope) (shape: Std.Described.Shape) (keyText: k → Text) (toData: v → Data)
    (entryData: (k, v) → Data) (keeps: v → Prop)
    (isEntry: ∀ (key: k) (value: v) => entryData (key, value) = DCase 0 [DText (keyText key), toData value])
    (entries: List (k, v)) (fits: ∀ (x: v) => keeps x → Json.fits scope shape (toData x))
    (kept: ∀ (key: k) (x: v) => (key, x) ∈ entries → keeps x):
    Json.fitsEntries scope shape (entries.map entryData) :=
  match entries with
    | [] => byComputing
    | [(key, value), ..rest] =>
      rewrite isEntry key value, fits value (kept key value (Inl byComputing)) then
        entriesFit scope shape keyText toData entryData keeps isEntry rest fits (key x mem => kept key x (Inr mem))

theorem textBack ∀ [a: Type] [auto codec: Json.Codec a] [keeps: a → Prop]
    (law: When a codec keeps)
    (x: a) (kept: keeps x) (mapless: Json.mapless [] (Json.shapeOf a))
    (keys: Json.shapeKeysApart (Json.shapeOf a)) (nests: Json.nestsWithin Json.maxDepth (Json.shapeOf a)):
    Json.decodeText (Json.encodeText x) = Ok x :=
  Json.textReadBack x (decodeEncode law x kept) mapless keys nests

theorem entriesBack ∀ (item: Std.Described v) (keyText: k → Text) (keyOf: Text → Result k Text)
    (entryData: (k, v) → Data) (keeps: v → Prop)
    (isEntry: ∀ (key: k) (value: v) => entryData (key, value) = DCase 0 [DText (keyText key), item.toData value])
    (entries: List (k, v))
    (keyBack: ∀ (key: k) => keyOf (keyText key) = Ok key)
    (back: ∀ (x: v) => keeps x → item.fromData (item.toData x) = Ok x)
    (kept: ∀ (key: k) (x: v) => (key, x) ∈ entries → keeps x):
    Result.traverse (entries.map entryData) (Std.Described.entry item keyOf) = Ok entries :=
  match entries with
    | [] => byComputing
    | [(key, value), ..rest] =>
      rewrite Result.traverseCons (Std.Described.entry item keyOf) (entryData (key, value)) (rest.map entryData),
          isEntry key value,
          keyBack key,
          back value (kept key value (Inl byComputing)),
          entriesBack item keyText keyOf entryData keeps isEntry rest keyBack back (key x mem => kept key x (Inr mem))

theorem map ∀ [k v: Type] [auto ord: Ord k] [auto key: Json.Key k] [auto codec: Json.Codec v] [keeps: v → Prop]
    (keys: Json.FaithfulKey k key)
    (item: When v codec keeps):
    When (Map k v) Map.instJsonCodec (held => ∀ (at: k) (x: v) => (at, x) ∈ held.toList → keeps x) :=
  {
    whole = byComputing,
    fits = (scope held kept =>
      rewrite Json.resolveWhole scope codec.described.shape item.whole then
        entriesFit scope codec.described.shape key.toText codec.described.toData
          ((entryKey, value) => DCase 0 [DText (key.toText entryKey), codec.described.toData value])
          keeps
          (entryKey value => byComputing)
          (Map.toList held)
          (item.fits scope)
          kept),
    back = (held kept =>
      rewrite entriesBack codec.described key.toText key.fromText
            ((entryKey, value) => DCase 0 [DText (key.toText entryKey), codec.described.toData value])
            keeps
            (entryKey value => byComputing)
            (Map.toList held)
            keys.back
            item.back
            kept,
          Map.fromListToList held)
  }

-- Five fields, one a time and one a kept word.
@[json, json.names "snake_case"]
type Reason = | Completed | NotPlanned | @[json.other] Other (word: Text)

def Reason.unlisted: (reason: Reason) → Prop
  | Other word => word ∉ ["completed", "not_planned"]
  | _ => Unit

@[json]
type Payment = {
  id: Text,
  amount: SafeNat,
  created: Instant,
  reason: Reason,
  note: Option Text
}

theorem Reason.law: IsWhen Reason Reason.unlisted := {
  whole = byComputing,
  fits = (scope reason _ => match reason with | Completed | NotPlanned | Other _ => byComputing),
  back = (reason new =>
    match reason with
      | Completed | NotPlanned => byComputing
      | Other word => rewrite List.lookupNone [("completed", Completed), ("not_planned", NotPlanned)] word new)
}

theorem Payment.law: IsWhen Payment (payment => payment.created.inTextRange ∧ payment.reason.unlisted) :=
  let note := Json.faithfulOption Json.faithfulText
  {
    whole = byComputing,
    fits = (scope payment (_, reason) =>
      let inner := scope.inside (Json.shapeOf Payment)
      rewrite payment.amount.fits, Reason.law.fits inner payment.reason reason, note.fits inner payment.note),
    back = (payment (dated, new) =>
      let created: Instant.read payment.created.text = Some payment.created :=
        Instant.readText payment.created dated.read
      let read := Reason.law.back payment.reason new
      rewrite SafeNat.ofNatOfValue payment.amount, created, read, note.back payment.note)
  }

-- by hand, as today
theorem Payment.byHand ∀ (payment: Payment) (whole: payment.created.inTextRange)
    (unknown: ∀ (word: Text) => payment.reason = Other word → word ∉ ["completed", "not_planned"]):
    Json.decode (Json.encode payment) = Ok payment :=
  let read: Json.valueOf (Json.dataOf payment.reason) = Ok payment.reason := match payment.reason, unknown with
    | Completed | NotPlanned, _ => byComputing
    | Other word, unknown =>
      rewrite List.lookupNone [("completed", Completed), ("not_planned", NotPlanned)] word (unknown word byComputing)
  let fits: ∀ (scope: Std.Described.Scope) => Json.fits scope (Json.shapeOf Reason) (Json.dataOf payment.reason) :=
    scope => match payment.reason with | Completed | NotPlanned | Other _ => byComputing
  let created: Instant.read payment.created.text = Some payment.created := Instant.readText payment.created whole.read
  let note := Json.faithfulOption Json.faithfulText
  let inner := Std.Described.Scope.empty.inside (Json.shapeOf Payment)
  Json.decodeEncode payment
    (rewrite payment.amount.fits, fits inner, note.fits inner payment.note)
    (rewrite SafeNat.ofNatOfValue payment.amount, created, read, note.back payment.note)

theorem Payments.readBack ∀ (payments: List Payment)
    (kept: ∀ (payment: Payment) => payment ∈ payments → payment.created.inTextRange ∧ payment.reason.unlisted):
    Json.decode (Json.encode payments) = Ok payments :=
  decodeEncode (list Payment.law) payments kept

-- a parameter
@[json]
type Page (item: Type) = { data: List item, more: Option item }

theorem Page.law ∀ [item: Type] [auto codec: Json.Codec item] [keeps: item → Prop]
    (each: When item codec keeps):
    IsWhen (Page item) (page =>
      (∀ (x: item) => x ∈ page.data → keeps x) ∧ ∀ (x: item) => page.more = Some x → keeps x) :=
  let data := list each
  let more := option each
  {
    whole = byComputing,
    fits = (scope page (all, last) =>
      let inner := scope.inside (Json.shapeOf (Page item))
      rewrite data.fits inner page.data all, more.fits inner page.more last),
    back = (page (all, last) => rewrite data.back page.data all, more.back page.more last)
  }

-- a sum of objects
@[json, json.tag "type"]
type Source =
  | Card (last4: Text)
  | Paid (at: Instant)
  | @[json.other] Unlisted (tag: Text)

def Source.kept: (source: Source) → Prop
  | Card _ => Unit
  | Paid at => at.inTextRange
  | Unlisted tag => tag ∉ ["Card", "Paid"]

theorem Source.fits ∀ (scope: Std.Described.Scope) (source: Source) (kept: source.kept):
    Json.fits scope (Json.shapeOf Source) (Json.dataOf source) :=
  match source with
    | Card _ | Paid _ => byComputing
    | Unlisted tag =>
      let card: ("Card" == tag) = False := same => kept (Inl same)
      let paid: ("Paid" == tag) = False := same => kept (Inr (Inl same))
      rewrite card, paid

theorem Source.back ∀ (source: Source) (kept: source.kept): Json.valueOf (Json.dataOf source) = Ok source :=
  match source with
    | Card _ => byComputing
    | Paid at =>
      let inRange: at.inTextRange := kept
      let read: Instant.read at.text = Some at := Instant.readText at inRange.read
      rewrite read
    | Unlisted tag => byComputing

-- A desk whose loans have a time, and what keeps the condition.

@[json]
type Loan = { borrower: Text, @[json.as Json.seconds] taken: Instant }

@[json]
type Desk = { tool: Text, loans: List Loan }

def Loan.onSecond (loan: Loan): Prop := Instant.ofSeconds loan.taken.toSeconds = loan.taken

theorem Loan.law: IsWhen Loan (loan => loan.onSecond) :=
  { whole = byComputing, fits = (scope loan _ => byComputing), back = (loan onSecond => rewrite onSecond) }

theorem Desk.law: IsWhen Desk (desk => ∀ (loan: Loan) => loan ∈ desk.loans → loan.onSecond) :=
  let loans := list Loan.law
  {
    whole = byComputing,
    fits = (scope desk kept => rewrite loans.fits (scope.inside (Json.shapeOf Desk)) desk.loans kept),
    back = (desk kept => rewrite loans.back desk.loans kept)
  }

theorem Desk.fileReadBack ∀ (desk: Desk) (kept: ∀ (loan: Loan) => loan ∈ desk.loans → loan.onSecond):
    Json.decodeText (Json.encodeText desk) = Ok desk :=
  textBack Desk.law desk kept byComputing byComputing byComputing

-- what the service does
def Desk.lend (desk: Desk) (borrower: Text) (now: Instant): Desk :=
  { desk | loans = [{ borrower, taken = Instant.ofSeconds now.toSeconds }, ..desk.loans] }

theorem secondIsWhole ∀ (at: Instant):
    Instant.ofSeconds (Instant.ofSeconds at.toSeconds).toSeconds = Instant.ofSeconds at.toSeconds :=
  let same: at.sinceEpoch / 1000000 * 1000000 / 1000000 = at.sinceEpoch / 1000000 := arithmetic
  Eq.cong Instant.ofSeconds same

theorem Desk.lendKept ∀ (desk: Desk) (borrower: Text)
    (now: Instant) (kept: ∀ (loan: Loan) => loan ∈ desk.loans → loan.onSecond):
    ∀ (loan: Loan) => loan ∈ (desk.lend borrower now).loans → loan.onSecond :=
  loan mem =>
    match mem with
      | Inl same => rewrite <- same then secondIsWhole now
      | Inr before => kept loan before
