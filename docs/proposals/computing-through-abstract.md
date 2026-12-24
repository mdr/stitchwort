# Unforgeable values that proofs can still compute through (SW-8036)

**Status:** 24 December 2026, a paper lane: nothing in the tree changed. Follows
`abstract-types.md` (D3867, D3868). Two questions for Matt in §7.

How claims are marked: **[checked]** read in the code or docs at the place given;
**[run]** tried today on the batch 38 compiler
(`scratchpad/ver-batch38/stitchwort`), the probe quoted in §5; **[cited]** from a page
fetched today, listed in Sources; **[inferred]** reasoning, not run.

## 1. In plain words

**The problem.** `abstract type` does two things at once. Outside the type's home
nobody can build or take apart a value; and every function in the home is *sealed*: a
proof outside can't compute through it unless the whole goal has no variables in it.
Two new libraries want the first and are hurt by the second:

- `Sql.Closed` is a token only `Sql.transaction` holds, so that a program can't begin
  a transaction by hand. The function that puts the token in, `Sql.Closed.around`, is
  in the home, so it is sealed, and every proof about a transaction starts with three
  lines that get past the seal. So will every proof a user writes about a service's
  transactions.
- `FieldOf` (`.owner` as a field's name, getter and setter) should not be buildable
  with the wrong name, but `(.owner).get parcel` must compute to `parcel.owner` in a
  proof about any `parcel`. Made abstract, it would not.

**The change.** Two small things, and no new kind of type.

1. *A pattern, no language change:* what must not be forged is carried as a **stamp**:
   a small abstract type with nothing in it, held in a field of an ordinary record.
   `FieldOf` stays an ordinary record whose fields anyone reads, with one more field
   whose type names the steps, the getter and the setter it vouches for. This works on
   today's compiler [run].
2. *One mark, for the one function that applies a stamp:* a home may mark a function
   `@[computing]`, and that function is not sealed. `Sql.Closed.around` gets it.
   With it comes a fix that is needed anyway (§5, finding 1): the checker must refuse
   to *fill in* a hidden value where it refuses to let the user write one.

**What it should do.** The three lines go from each proof about a transaction
(3 proofs today; estimated, every later proof about a service that saves). `FieldOf`
reads and writes compute on variables, and a field with the wrong name is a type
error. Bag, BiMap, Secret and the sockets are untouched. The kernel is untouched.

**Before and after**, the library's own proof that a refused transaction leaves the
model alone (`Sql/AbilityLaws.sw` on `lane/SW-7999`):

```
-- today                                          -- with @[computing] on Sql.Closed.around
theorem Sql.transactionRefusedExample … :=        theorem Sql.transactionRefusedExample … :=
  match Sql.Closed.aroundIs with                    match applied: write.apply state with
    | Witness closed same =>                          | Ok after => byComputing
      rewrite same then                               | Err clash => byComputing
        match applied: write.apply state with
          | Ok after => byComputing
          | Err clash => byComputing
```

The right-hand proof is the one the library had before `Sql.Closed` existed
(`sql-library.md` on that branch: "after which the model computes as before")
[inferred: not run, since no compiler has the mark].

**What it does not do.** `Sql.Closed` is not airtight today and this doesn't make it
so: a program can take the token out of a transaction's mark with a handler of its own
(§5, finding 2) [run]. It stops a transaction begun by the obvious routes, which is
what the review that asked for it found.

## 2. What was decided, and what relies on it

**D3867** (Matt, 2 Dec 2026, `docs/worklog/2026-12-02.md`): "add abstract type, one
switch per type that hides its insides from callers." The paper's reason
(`abstract-types.md` §1): callers reached inside `Bag`, which hid a missing function
and tied nine AoC files to the representation.

**D3868** (same day): "an abstract type's functions compute on values but not on
variables; measure the friction on Bag." Matt's words in §6a: "whatever we need to
reason about the implementation as an abstract type should be provided by the lemmas".
The reason sealing was tied to abstraction is in the question as put to him: "if bodies
compute everywhere, outside proofs can lean on how a function is written, and goals
show the insides (`Quot.lift …`)". So the seal was for **representation independence**:
std can change how a bag is stored by re-proving its own lemmas.

Neither decision was about forging. The paper said so and pointed the other way: "'no
caller can build one' … a prover can't use it"; an invariant belongs in a proof field
(§2.2), and "anyone may read it, only I may build it" was option D, turned down as
"more to learn, for one use" (§4). The two libraries are the first uses that a proof
field doesn't cover: a capability (`Sql.Closed`), and a fact about a *name*, which the
logic can't state (`FieldOf`).

**The author's two findings hold** [checked, run]. Building is refused by `E-ABSTRACT`
where the elaborator resolves a constructor, field or pattern (`check_abstract`,
`crates/elab/src/abstract_types.rs:445`), separately from sealing, which is the
`opaque` mark on each `def` of the home (`seals`, line 155). A sealed function unfolds
outside the home only inside a goal with no variable and no unknown, whose sides
compute to plain data (`closed_sealed`, line 760).

**Every abstract type in std** [checked: `grep 'abstract type'` on main and both
branches]. "Stops building" means the home offers no function that makes a value from
plain parts.

| Type | Home's functions | Relies on nobody building one? | Relies on the seal against proofs? |
| --- | --- | --- | --- |
| `Bag` | 20 | no: its invariant is a proof field | **yes**: D3868's purpose |
| `BiMap` | 24 | no: likewise | **yes** |
| `Secret` | `of`, `reveal`, `fromEnv` | no: `Secret.of` is public | no: it relies on no `.value`, no printing, `==` or JSON by accident |
| `Net.Socket`, `Net.Listener` | `fromNumber`, `toNumber` | no: `fromNumber` is public | no |
| `Sql.Closed` (lane/SW-7999) | `around` | **yes** | no |
| `FieldOf` (lane/SW-7788-build) | not abstract today | **wanted** | must compute |

I found no abstract type in the parser (the brief's "the parser's marks"): none on
main or either branch. So separating the two jobs would lose nothing for Secret and
the sockets, and the seal matters to exactly Bag and BiMap.

## 3. The options

### Option 0: the stamp, no language change (recommended, for `FieldOf`)

An abstract type with one constructor and nothing to read, whose *type* says what it
vouches for; an ordinary record carries it.

```
--| Vouches that `steps`, `get` and `put` are of one field. Only the compiler
--| (for `.owner`) and `then` make one.
abstract type FieldOf.Genuine (r: Type) (a: Type)
    (steps: List FieldOf.Step) (get: r → a) (put: r → a → r) = | Checked

type FieldOf (r: Type) (a: Type) = {
  steps: List FieldOf.Step, get: r → a, put: r → a → r,
  putGet: …, getPut: …, putPut: …,
  genuine: FieldOf.Genuine r a steps get put
}

def FieldOf.then (outer: FieldOf r a) (inner: FieldOf a b): FieldOf r b :=
  { steps = outer.steps ++ inner.steps, get = …, put = …, …, genuine = outer.genuine.then inner.genuine }
```

`FieldOf.then` and `FieldOf` are outside the stamp's home (`Std.FieldOf.Genuine`), so
they are ordinary: a proof computes through them.

```
theorem reads ∀ (parcel: Parcel): (.weight.grams: FieldOf Parcel Nat).get parcel = parcel.weight.grams :=
  byComputing
```

What happens today, on a model with the stamps for `weight` and `grams` made by two
home functions standing in for the compiler [run, §5]: `reads`, the same for `put`,
and `steps = ["weight", "grams"]` check by `byComputing` on a variable; `{ weight |
steps = ["owner"] }` is `E-RECORD-UPDATE` ("updating `steps` needs `genuine` updated
too"); a literal with another field's stamp is `E-TYPE-MISMATCH`; `Genuine.Checked` by
hand is `E-ABSTRACT`.

*Cost:* one field and one type in the library. The compiler's rule for `.owner`
(`field_value.rs`) elaborates "the record literal a user could write"; it must build
the `Checked` itself, in the user's file, without `E-ABSTRACT` firing on its own term.
Every option needs that: the value is always written outside the home. *The errors
are worse than a purpose-made one:* a forger is told about a type mismatch in
`genuine`, not "a field is written `.owner`"; `FieldOf.Genuine`'s doc is where that
is said.

*For `Sql.Closed`:* it is already this pattern (`Sql.Mark` carries the token). What
no rearrangement removes is the three lines: whichever function builds the token is in
the home, so it is sealed; it must take the body, a variable; and std has no private
names, so a sealed constant `Sql.Closed.held` that an ordinary `Sql.transaction` could
pass along (which *would* compute: the model never looks at the token) is a token
anyone may name. I looked for a fourth way (where `around` is defined, a lemma that
needs no witness, what counts as closed) and found none [inferred].

### Option 1: one function of the home marked as computing (recommended, for `Sql`)

```
abstract type Sql.Closed = | Token

@[computing]
def Sql.Closed.around (body: () → {Sql db, Fail, Throw r} a): {Sql db, Fail, Throw r} a :=
  Sql.transactionWith Sql.Closed.Token body
```

`Sql.Closed.aroundIs` and the three lines in each proof go (§1's example). A goal may
then show `Sql.transactionWith Sql.Closed.Token body`: the constructor is seen, and
still can't be written. An attribute, so no new syntax and nothing for the two
formatters.

`FieldOf` could use this instead of a stamp: `abstract type FieldOf`, with `get`,
`put`, `steps` and the three laws each restated as a `@[computing]` function or a
theorem of the home, since a field can't be read outside. Six declarations to say
"reading is allowed"; the stamp says it with none.

*Cost:* the elaborator skips sealing for a marked `def` (one test in `seals`), and the
check of §5, finding 1, without which the mark hands the token to anyone in one line.
The mark is a way to undo D3868 function by function, so review must hold it to
functions that neither take nor return the abstract type; the compiler can enforce
that (`E-COMPUTING-ABSTRACT` if the type is in the function's own type) [inferred].

### Option 2: a second kind of type, built only at home, read anywhere

OCaml's `private` type: "can be de-structured normally in pattern-matching" but
"cannot be constructed directly" [cited, O1]. The home's functions are ordinary.

```
readonly type FieldOf (r: Type) (a: Type) = { steps: …, get: r → a, put: r → a → r, … }
readonly type Sql.Closed = | Token
def Sql.Closed.around … := Sql.transactionWith Sql.Closed.Token body   -- ordinary: computes
```

Both libraries read well, and both proofs are as in option 1. *Cost:* a keyword, both
formatters, the guide, a second switch per type to choose between; the same finding-1
check; and it reverses the earlier paper's "no per-part privacy". `abstract type`
would be needed no less: Bag and BiMap want reading refused. Two libraries, one of
which the stamp already serves, don't pay for it.

### Option 3: seal only the home's functions whose type mentions the abstract type

No mark: `Sql.Closed.around`'s type has no `Sql.Closed` in it, so it would compute.
`FieldOf` by the stamp. *Cost:* a rule nobody sees in the source, and it changes the
existing homes: a helper of `Bag` over its map of counts would unfold. Option 1 with
its compiler check is this rule said out loud, one function at a time.

### What other languages do [cited, fetched 24 December 2026]

| Language | Build refused, functions still compute? | How |
| --- | --- | --- |
| **OCaml** [O1] | Yes: `private` variant and record types are read by matching, not built. No proofs | option 2 |
| **Haskell** [H1, H2] | Yes: export `T` without constructors, and a one-way pattern synonym ("can only be used in a pattern context") to read. No proofs | option 2, by hand |
| **Lean 4** [L1-L4] | In part. `private mk ::`: "code outside the defining module can't construct new instances"; unfolding is separate (`@[irreducible]` is "used by the elaborator … they do not affect the kernel"; in a `module`, bodies are "not exposed by default" and `@[expose]` opts in). A forum report says the generated `casesOn` and tactics still reach private fields and build values (not official) | names and bodies are separate switches: options 1, 2 |
| **Rocq** [R1, R2] | The reverse: `Private` inductives refuse *matching* outside the module, not building. The manual warns that reducing the module's functions can expose a match to unification, the error coming only at `Qed`: finding 1's cousin | - |
| **Agda** [A1, A2] | No: `abstract` hides both ("do not reduce", "do not expose their constructors"), as `abstract type` does. `opaque`/`unfolding` control unfolding only. No documented way to hide constructors while functions reduce was found | D3868 as it is |

Rocq's and Lean's entries are the lesson for §5: where functions compute, the checker
itself can write the hidden value.

## 4. Kernel and hashes

No option touches the kernel [checked: sealing is the `opaque` mark and `unfolding`
lists the kernel already checks; `E-ABSTRACT` is the elaborator's]. Each option makes
the elaborator accept terms the kernel already accepts for an ordinary type, so
nothing false becomes provable: "unforgeable" is a promise about what programs can be
*written*, which no theorem relies on (`abstract-types.md` §5.3).

Hashes: the `opaque` flag is in a definition's hash and the `abstract` mark is not. A
function marked `@[computing]` hashes as an ordinary `def`: `Sql.Closed.around` and
what uses it move once (the library isn't merged). The stamp adds a field to
`FieldOf`, also unmerged.

## 5. Can a value be forged? What was tried

On a two-namespace project (`Home` declares `abstract type Pass = | Token`, an
ordinary `Mark = | Begin (pass: Pass) | End (pass: Pass)`, `Pass.use`, `Pass.around`,
a lemma `Pass.aroundIs` of the Sql shape; `Out` tries to get a `Pass`), and on
`lane/SW-7999`'s library [all run]:

| Route | Result today |
| --- | --- |
| Constructor by hand, `Pass.Token` | refused, `E-ABSTRACT` |
| The witness of `∃ pass, …` | refused, `E-PROP-ELIM` |
| Record update of a stamped record | refused, `E-RECORD-UPDATE` |
| Another field's stamp in a literal | refused, `E-TYPE-MISMATCH` |
| `match` on the abstract value | refused, `E-ABSTRACT` ("can't be matched on outside `Home`") |
| `Eq` transport | needs a value of a type equal to `Pass`; nothing proves two distinct types equal [inferred, not run] |
| **The unifier** (finding 1) | **accepted** |
| **A handler that keeps the mark** (finding 2) | **accepted** |

**Finding 1: the checker fills in what the user may not write.** `E-ABSTRACT` looks at
what the source resolves, not at what unification solves. With a home theorem whose
statement shows the constructor (`theorem Pass.shown: Pass.use Token 0 = Pass.use
Token 0`), this checks outside the home, and a test that matches on `Begin viaUnifier`
runs:

```
def grab [pass: Pass] (same: Pass.use pass 0 = Pass.use pass 0): Pass := pass
def viaUnifier: Pass := grab Pass.shown
```

Today that needs the home to show its constructor in a statement, and
`Sql.Closed.aroundIs` hides it under `∃`, so Sql is not exposed. But it is exactly
what computing opens. On an ordinary type, with `Open.around n := Open.use Key n`:

```
def grabOpen [open: Open] (same: Open.around 0 = Open.use open 0): Open := open
def viaComputing: Open := grabOpen byComputing      -- checks; the test finds `Key`
```

So options 1, 2 and 3 all need the fix: an unknown of an abstract type that the
elaborator solves outside the home with a term naming a hidden constructor or field is
`E-ABSTRACT`, unless it sits where only a proof is (a proposition's argument). It is a
bug today whatever is decided, and worth its own ticket. The stamp is not exposed by
it: a stamp the unifier finds for `steps`, `get` and `put` is a true one, because its
type says which it is.

**Finding 2: `Sql.Closed` leaves through a handler.** `Sql.Mark` is an ordinary type
and handlers are passed marks, so on `lane/SW-7999`'s library this checks:

```
def keeping (prog: () → {Sql () | e} a): {e} Option Sql.Closed :=
  handle prog() with
    | return _ => None
    | Sql.ask statement, resume => None
    | Sql.write write, resume => None
    | Sql.mark mark, resume => match mark with
        | Begin closed => Some closed
        | Commit closed => Some closed
        | TakeBack closed => Some closed

def taken (): {Fail, Throw Text} Option Sql.Closed := keeping (() => Sql.transaction (() => ()))
def byHand (): {Sql (), Fail, Throw Text} Result () Text := match taken() with
  | Some closed => Sql.mark (Begin closed)
  | None => Ok ()
```

The library's doc admits the cousin of this ("a handler … that kept a mark and
performed it later would break this"); `forged-marks.sw.txt` on that branch lists three
routes and not this one. It is for the Sql lane, and independent of this note: the seal
on `around` doesn't stop it, and nothing proposed here opens it wider.

## 6. Which decision each option changes

| Option | Changes |
| --- | --- |
| 0, the stamp | none |
| 1, `@[computing]` | **reopens D3868 in part**: "every `def` in the home is sealed" gains an exception the home's author chooses. The evidence: the seal was decided for representation independence (§2), and `Sql.Closed.around` has no representation to protect: three proofs carry three lines each for nothing |
| 2, a read-only type | reopens D3867's "one switch per type", and the earlier paper's settled "no per-field privacy" (its option D) |
| 3, seal by signature | changes D3868's rule for every home, Bag and BiMap included |

## 7. Recommendation, and questions for Matt

**The stamp for `FieldOf`, `@[computing]` for `Sql.Closed.around`, and the finding-1
check.** Cost [estimated, agent time]: the mark, its compiler check, docs and examples,
about 30 minutes; the finding-1 check, about 45 minutes, on Opus (the unifier); the
stamp in `FieldOf` and its compiler rule, about 30 minutes in the FieldOf lane.

*What would show it wrong:* a third library that wants reading allowed and building
refused, where the stamp's type would have to repeat a large record: then option 2 has
earned its keyword. Or the mark turning up on a function that takes the abstract type
(`Bag.count`): then it is undoing D3868 and the compiler check of option 1 should have
stopped it. Or the finding-1 check refusing ordinary programs (a `Bag` the unifier
solved from a home lemma's statement): then it must be narrowed to values whose home
offers no way to build them.

Numbers are for the orchestrator to assign.

- **Q1 (reopens D3868 in part): may a home mark one of its functions as computing?**
  *Problem:* every proof about a transaction opens with three lines that get past a
  seal which protects nothing there. *Change:* `@[computing]` on a `def` of the home
  that neither takes nor returns the abstract type (anything else is an error); that
  function unfolds in outside proofs like any other. *Should do:* three lines fewer in
  each transaction proof, the library's lemma `aroundIs` gone; Bag and BiMap as now.
  [rec: yes; the name `@[computing]` is a suggestion]
- **Q2: `FieldOf` by a stamp, with no new kind of type?** *Problem:* a field's name
  must not be forgeable, and its reads must compute. *Change:* `FieldOf` stays an
  ordinary record with one more field, `genuine`, of an abstract type that names the
  steps, getter and setter; the compiler writes it for `.owner`. *Should do:* reads
  and writes compute on variables; a wrong name is a type error, though one that
  speaks of `genuine` rather than of fields. [rec: yes; a read-only kind of type only
  if a third library asks]

Not a question: the finding-1 check is a bug fix under D3867 as decided (a hidden
value may not be had outside the home), and finding 2 goes to the Sql work.

## Sources

Fetched 24 December 2026.

- [O1] OCaml manual 5.3, "Private types": https://ocaml.org/manual/5.3/privatetypes.html
- [H1] Haskell 2010 Report, ch. 5 (export lists): https://www.haskell.org/onlinereport/haskell2010/haskellch5.html
- [H2] GHC User's Guide, "Pattern synonyms": https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/pattern_synonyms.html
- [L1] Lean reference, "Inductive Types" (private constructors): https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/
- [L2] Lean API, `Lean.ReducibilityStatus`: https://lean-lang.org/doc/api/Lean/Declaration.html
- [L3] Lean reference, "Source Files and Modules": https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/
- [L4] Lean Zulip archive, "Meaning of private structure constructor/fields" (31 Jul 2025; a user's report, not official): https://leanprover-community.github.io/archive/stream/270676-lean4/topic/Meaning.20of.20private.20structure.20constructor.2Ffields.html
- [R1] Rocq 9.0 manual, "Variants and the match construct" (private inductive types; the fetch paraphrased this section rather than quoting it): https://rocq-prover.org/doc/V9.0.0/refman/language/core/variants.html
- [R2] Rocq 9.0 manual, "Modules": https://rocq-prover.org/doc/V9.0.0/refman/language/core/modules.html
- [A1] Agda, "Abstract definitions": https://agda.readthedocs.io/en/latest/language/abstract-definitions.html
- [A2] Agda, "Opaque definitions": https://agda.readthedocs.io/en/latest/language/opaque-definitions.html
