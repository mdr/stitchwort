# SW-5554: review of rule 3's new allowances, F2's opaque `%body`, and `T.ext`

Independent review (Opus, paper lane, 2 Dec 2026) of commits 3087551b1 (`first_order`
reads past proof fields and `Quot.mk`'s type and relation), b3db8af42 (F2) and 73faca8a3
(`T.ext`), against §6a rule 3 of `docs/proposals/abstract-types.md` and D3868 ("compute
on values, not on variables"). Probes were run with the lane's release binary (built
14:04, after the three commits); the probe projects are in the reviewer's scratch folder
and are quoted below so they can be re-run.

**Verdict.** No route found by which a proof outside a home gets a fact about every value
through the new allowances. One justification in the code and in the bag-pilot report is
wrong (R1: the relation is *not* fixed without unfolding), with no exploit found; two
low findings. F2 and `T.ext` are clean.

## Findings, by severity

### R1 (medium; wording plus a D3868 question): `Quot.mk`'s relation is compared under binders with sealed functions unfolded

The doc comment on `first_order` and the report say `Quot.mk`'s type and relation "are
fixed by the type of the value": "two quotient values of the same type have convertible
`A` and `R` without unfolding anything". That's false. The type is fixed with the sealed
functions stuck, but the *value's* `R` after evaluation is whatever the home's body put
there, which need only be convertible to the type's `R` with the home's functions
unfolded. The final `conv(a, b)` in `closed_sealed_refl` (and the kernel checking the
helper) compares the `Quot.mk` spines argument by argument, relation included, so it goes
under the relation's binders with the sealed functions transparent.

Probe (project `p2`, home `Counts`):

```
-- in the home
def Tally.yeses2 (tally: Tally): Nat := tally.yeses
def SameY (a b: Tally): Prop := a.yeses = b.yeses
def SameY2 (a b: Tally): Prop := a.yeses2 = b.yeses2
def Tally.wrap (t: Tally): Quot Tally SameY := (Quot.mk t: Quot Tally SameY2)

-- outside
type TBox = { q: Quot Tally SameY }
theorem relUnfolds: ({ q = Tally.empty.wrap }: TBox) = { q = Quot.mk Tally.empty } := byComputing
```

`relUnfolds` is accepted. Outside the home the two relations are not convertible:
`def mismatch: Quot Tally SameY := (Quot.mk Tally.empty: Quot Tally SameY2)` is
`E-TYPE-MISMATCH`, and the same equation with a variable `t` for `Tally.empty` is
`E-REFL`. So accepting `relUnfolds` compared `a.yeses2 = b.yeses2` with
`a.yeses = b.yeses` for variables `a`, `b`, unfolding `yeses2`.

**Why I don't think it leaks.** The conclusion is still a closed equation about values,
and it is true in any model in which the home type-checks (the home's typing of `wrap`
is what makes the two relations equal). Nothing takes `A` or `R` back out of a quotient
value: `Quot.lift`, `Quot.ind` and `Quot.sound` see only the representative, and the two
sides of an equation have one type, so `a = b` can't be turned into `R1 = R2`. I tried to
put the relation somewhere first-order data could expose it:

- as a data type's parameter (`W SameY` vs `W SameY2`): the two sides then have different
  types, refused by the sealed elaborator before rule 3;
- as an indexed family's field (`MkI (R)`): the field is a type former, so `plain_data`'s
  `functions` test lets it through (it is erased), but `first_order` walks it (its sort is
  `Type`, not `Prop`) and refuses the lambda.

**What to change.** At least the justification, in `first_order`'s doc and the report:
the type and relation "can't be taken out of a value, and the two sides share one type,
so whatever comparing them computes stays inside this equation, which holds whenever the
home type-checks"; and add `relUnfolds` as an accept example so the behaviour is pinned.

**Decision for Matt (D question).** Is D3868's "compute on values, not on variables" a
rule about the *outcome* (no fact about a variable reaches the caller), which this
meets, or about the *procedure* (a closed computation never runs a sealed function on a
variable), which this breaks? If the procedure, the comparison has to skip `Quot.mk`'s
first two arguments, which needs a comparison other than `conv` (and the kernel's check
of the helper would still compare them). [rec: the outcome; keep the change, fix the
wording.]

### R2 (low): the normal form is computed inside proof fields too

`quote_at_most` reads back the whole value, proof fields included, before
`first_order` ignores them. A proof field holding a lambda (the report's own
`fact = t => …` case, and probe `proofField` below) is read back under its binder with
the sealed functions transparent. Nothing is learnt from it, since the result is
discarded and `conv` and the kernel compare it by rule I without looking inside, but it
is computation on a variable in the procedural sense of R1, and it spends the
`NORMAL_FORM_CAP` and step budget on terms that are never used: a large proof field (a
bag's `positive` proof is a small call today, since a theorem is frozen by rule F) could
push a closed equation past the cap and refuse it falsely. A read-back that writes a
placeholder for a proof field would make it cheaper and keep the procedure clean. Worth a
small ticket; not blocking.

### R3 (low; test strength): `abstract-type-leak-quot` is refused before `first_order`

The new reject project states its equation at `Fns = Quot (Tally -> Nat) Same`. A bare
quotient type isn't `Value::Data`, so `plain_data` refuses it at its first line, and the
project never reaches the new `Quot.mk` branch of `first_order`: removing the
representative check would leave it passing. The route the commit opened is a quotient
*inside* data, as `Map` has. Probe `repInBox` reaches it and is refused, as it should be:

```
def Same (f g: Tally -> Nat): Prop := f = g
type Box = { q: Quot (Tally -> Nat) Same }
theorem repInBox: ({ q = Quot.mk (t => (t.vote True).yeses) }: Box) = { q = Quot.mk (t => t.yeses + 1) } := byComputing
-- E-REFL
```

Recommend replacing (or adding to) the project's equation with the `Box` form.

## The questions in the brief

**1. A fact about every value through the new allowances?** None found.

- *Proof field whose proposition mentions a bound lambda* (probe `proofField`:
  `type Fact = { n: Nat, fact: (t: Tally) -> (t.vote True).yeses = t.yeses + 1 }`,
  equation `{ n = Tally.empty.yeses, fact = … } = { n = 0, fact = … }`): accepted, as
  intended. The field's proposition is fixed by the constructor, the earlier fields
  (compared as data first) and the type's parameters (fixed by the stated type); the
  caller had to hold a proof of it to write either side, so projecting it from `a = b`
  gives nothing new.
- *Prop field carrying data by large elimination*: `E-PROP-ELIM` allows elimination into
  data only for a proposition whose every field is a proof (so a witness inside an
  `Exists` stays inside), plus `J`. Rule S and rule K are the two ways a proof reaches a
  data computation. Rule S takes the one branch there is. Rule K fires on `J` when the
  ends are convertible, and the ends can be functions, but the `J` needs a closed proof
  of `F = G` to begin with, which the caller only has if it already knows the fact. Acc
  recursion on a closed proof is stuck, since theorems are frozen (rule F), so its normal
  form is not first-order and it is refused.
- *Relation or type chosen by the caller*: a home function taking `R` gives the two sides
  different types unless the relations are sealed-convertible; refused by the
  elaborator, not rule 3. The value-side version is R1.
- *Lambda through `Quot.mk`'s type argument*: the type argument isn't walked, but nothing
  reads it back out, as with R1; a lambda as the *representative* is refused (R3's
  probe). `Map`'s type argument carries the `Ord` dictionary (functions); the same
  argument applies.
- *Equality of proofs used to transport*: transport along `a = b` is sound in the model
  whatever the proof fields hold, and two sides with equal data have proof fields of
  one proposition.
- *A `∀ x, f x = g x` field equal by irrelevance*: two bags whose data agree are equal
  whatever their proof fields say, but both proof fields prove the same proposition, so
  the equation states nothing about `f` and `g`. A *parameter* of that shape (`PBox (∀ x,
  …)`) is refused by `plain_data` (a `Pi` argument).

**2. Is "proof irrelevance makes proof fields harmless" right for this kernel?** Yes.
`docs/core.md` rule I: two values both *marked* proofs are equal, nothing inside either
looked at, and the kernel derives every mark from a sort it computed. A constructor
field's mark is `Ctor::field_sorts`, which the kernel computes at the type's declaration
(`check.rs` 4041-4104, re-derived by `recompute_field_sorts` on the trusted path), so
`first_order`'s test (`field_sorts[k] == Prop`) is exactly the set of fields conversion
compares by rule I. `Term::Ctor` holds fields only, no parameters, so the index `k` lines
up. Irrelevance is definitional for every proof, not just some; the gaps the doc names
are *unknown* marks (completeness only, never a field) and the precondition that both
values have one type, which holds here because the statement was elaborated at one type
and fields are compared left to right. A field whose type lives in a sort that is only
sometimes `Prop` would be walked, a false refusal at worst; none exists today (no
universe polymorphism).

**3. F2's opaque `%body`.** Clean. The copy is made opaque only when the def's unfolding
list is non-empty, and `opaque_unfold` returns early unless `unfolds_only_sealed`, so a
non-empty list means `f` and everything in its list are sealed, i.e. `f` is in a home.
An `opaque def` outside any home has either no list (copy transparent, as before) or no
`f.unfold` at all, so nothing outside a home changes. Outside the home `%body` is
reachable only through `f.unfold`, which is `E-ABSTRACT` there, and rule 3's
`sealed_reach` never follows a theorem's proof, so it can't get there either. Opacity is
a checking flag, not used when running. The list is right: the copy's body is `f`'s, which
checked with `f`'s list; `f.unfold` unfolds `f` and the copy, and its proof compares
syntactically equal leaves. One untidiness, not a fault: the first sealed def of a home
(empty list) keeps a transparent copy, later ones an opaque one; both behave the same
inside the home, since the opaque one is sealed (its path is in the home) and so in every
later declaration's set.

**4. `T.ext`.** Clean, with one design note. Probes: `a.ext b ? ?` (dot call) outside
`Counts` is `E-ABSTRACT`, as is the name. The std's `Bag.ext`, stated with `count`, is
accepted outside `Std.Bag` (no false refusal). The check runs in `check_abstract_def` on
the def's id, so an alias or a dot call doesn't get round it.

Design note, not a bug in this commit: the check is by name. A home theorem stating the
fields under any other name (`theorem Tally.sameFields ∀ (a b: Tally) (y: a.yes = b.yes)
(n: a.no = b.no): a = b := Tally.ext a b y n`) is usable outside (`Tally.sameFields a b ? ?`
leaves goals `a.yes = b.yes` that the caller can't even write). That's the home choosing
to publish a statement about its representation, which §6a allows, so it's consistent;
but a general rule ("a home theorem whose statement projects the abstract type's fields
is `E-ABSTRACT` outside") would cover `T.ext` without the name test and catch any lemma
generated for the type (derive code, update lemmas) that states fields. Worth a backlog
ticket for the proposal's author to weigh.

## Probes run

| Probe | Where | Result |
|---|---|---|
| `abstract-type-leak-quot` as committed | p1 | E-REFL (from `plain_data`, see R3) |
| `repInBox`: lambdas as a quotient's representative inside a record | p2 | E-REFL, from `first_order` |
| `relUnfolds`: value's relation differs from the type's until unfolded | p2 | accepted (R1) |
| `mismatch`: the same relations, sealed | p2 | E-TYPE-MISMATCH |
| `relVar`: `relUnfolds` with a variable | p2 | E-REFL |
| `proofField`: lambda proof field beside data | p2 | accepted (intended) |
| `extDot`: `a.ext b ? ?` outside | p2 | E-ABSTRACT |
| `viaOther`: field-stating home lemma under another name | p2 | usable (design note) |
| `Bag.ext` outside `Std.Bag` | p3 | accepted |
