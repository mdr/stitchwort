# A hidden value the checker works out (SW-8038)

**Status:** 24 December 2026, a paper: nothing in the compiler changes with it. It
follows `abstract-types.md` (D3867, D3868) and finding 1 of
`computing-through-abstract.md`. Two questions for Matt in §8. The branch below it,
`lane/SW-8038` at `a494b1631f`, holds a check built the other way (a walk over every
body); it is kept as a record and is not for merging. Rule A has since been built
(`lane/SW-8038-source`); §9 says what that showed and narrows the rule.

How claims are marked: **[run]** tried today, on a compiler of main before the fix
(`before`) or on the branch's (`after3`), probes in the lane's scratch folder;
**[checked]** read in the code or docs at the place given; **[cited]** from a page
fetched today, in Sources; **[inferred]** reasoning, not run.

## 1. The leak in one small program

```
namespace Home                               namespace Out
abstract type Pass = | Token                 def grab [pass: Pass]
def Pass.use (pass: Pass) (n: Nat): Nat := n     (same: Pass.use pass 0 = Pass.use pass 0)
theorem Pass.shown:                              : Pass := pass
  Pass.use Token 0 = Pass.use Token 0 := …   def stolen: Pass := grab Pass.shown
```

`Out` can't write `Token`: that is `E-ABSTRACT`. But `grab` leaves `pass` to be
worked out, and the only thing that fits `Pass.shown`'s statement is `Token`, so the
checker writes it. `stolen` checks, and a test that uses it runs [run, `before`].

**What a reader is promised today.** `docs/syntax.md`, "Abstract types": "Inside the
home it is an ordinary type. Outside, it is used only through the functions and
lemmas the home declares", and "**Hidden outside the home** (`E-ABSTRACT`): building a
value from its fields or constructors, reading a field …, updating one …, and taking
one apart". `docs/core.md`, the `E-ABSTRACT` row (main's wording): "Outside an
abstract type's home: building one, reading or updating a field, taking one apart, or
unfolding one of its sealed functions".

**What is broken, and what isn't.** Nothing false can be proved: the kernel accepts
`stolen` as it would for an ordinary type, and no theorem relies on hiding
(`abstract-types.md` §5.3: "a bug in the check could let a caller reach inside, never
prove something false"). What is broken is the promise about programs: `Out` holds a
`Pass` the home never made. That matters where a value stands for permission
(`Sql.Closed`, the stamp in `FieldOf`) or carries an invariant the home keeps without
a proof field. The same hole reads a field: SW-8071, §6.

## 2. Where the hidden constructor comes from

`E-ABSTRACT` looks at what the author writes. The checker writes terms too, and it
copies them from types. So the question before any check of bodies is how a type
that `Out` can see comes to hold `Token`. There are two ways, and only two were found.

**Source 1: a statement that shows it.** A declaration whose type has the constructor
or a field read written in it. Three shapes, all [run]:

- a lemma: `Pass.shown` above; `Pass.makeIs: Pass.make = Token`;
  `Tally.yesesIs: tally.yeses = tally.yes` (the field read);
- a value whose type is indexed by it: `aTag: Tagged Token`;
- a constructor of an ordinary type in the home: `Held: Holds Token`.

Every one of the ten routes of the lane's probe starts from one of these.

**Source 2: computing the home's instances.** The home's `def`s are sealed, and what
the checker works out from them stays folded as the home's own name: with
`Pass.makeIs` replaced by `byComputing`, `grab`'s unknown is solved as `Pass.make`,
a value the home made [run]. But the home's instances are not sealed. With no
statement showing anything:

```
abstract type Vault = { key: Pass, n: Nat }      -- the home offers no way to read `key`
instance Vault.instEntry: Entry Vault := { entry = { key = Token, n = 1 } }
instance Vault.instWraps: Wraps Pass Vault := { wrap = pass => { key = pass, n = 1 } }

def inside [pass: Pass] (same: (Entry.entry: Vault) = Wraps.wrap pass): Pass := pass
def key: Pass := inside byComputing              -- outside: checks, and `pass` is `Token`
```

Both sides compute through the instances to records, the records are compared field
by field, and the unknown gets the key [run: checks on `before`; `after3` reports
"`inside`'s implicit `pass` is worked out to be `Token`"]. This one was found while
writing this paper. It needs two instances that fit together, so it is rarer than
source 1, but it is a read of a field the home never offered.

Computing through instances is not a leak in itself. `Sized.size tally` computing to
`tally.yes`, or `Entry.entry` to a record, gives the unknown a value that running the
written call gives anyway [run: both check on `after3`, which refuses a worked-out
constructor that is returned, so the solutions were written folded]. The leak is only
where two computed terms are taken apart against each other.

## 3. Refusing it at the source or at the use

Four places to refuse, in the order the term travels.

**A. The statement is as hidden as what it shows.** A declaration whose type shows an
abstract type's constructor or field can be named only inside that type's home. The
compiler already has this rule for one name: `T.ext`, when its statement names
fields, is `E-ABSTRACT` outside the home, because "outside the home no caller can
state those hypotheses, so it is as hidden as the fields" [checked:
`abstract_types.rs`, `abstract_ext`, called where a name is resolved]. A is that
rule without the `.ext`. It reads the declaration's type and nothing else: no body
of a caller or a callee, no proof marks, no list of generated functions.

**B. It stays folded.** What computing gives is written as the home's name. This is
today's behaviour for sealed `def`s and for calls in general [checked:
`unify/solve.rs`, `rename`: "A glued call is written as the call"]. It is why source
2 is narrow. It does nothing for source 1.

**C. The unifier won't write it.** An unknown is not solved with a term that holds a
constructor or field hidden in the namespace being checked. The unifier already
refuses a solution that mentions a variable out of the unknown's scope, in the same
function [checked: `rename`, "Fails if `value` mentions … a variable the renaming
doesn't cover"; constructors are written by its `rename_in`, at `Value::Ctor`]. The
unknown then stays unsolved, and the error can say why.

**D. The body is walked** after elaboration and a hidden constructor refused where
the program would compute it. This is what the lane built.

| Route [run on the lane's probes] | A | C alone | D (`a494b1631f`) |
|---|---|---|---|
| 1 implicit worked out from `Pass.shown` | closed, at the name | closed | closed |
| 2 the same through `_` | closed | closed | closed |
| 3 from `Pass.makeIs: Pass.make = Token` | closed | closed | closed |
| 4 through a `let` | closed | closed | closed |
| 5 from a constructor `Held: Holds Token` | closed, at `Held` | closed | closed |
| 6 through a pipe or a section | closed | closed | closed |
| 7 inside a list (`[Pass.make] = [Token]`) | closed | closed | closed |
| 8 inside a pair | closed | closed | closed |
| 9 in a test | closed | closed | closed |
| 10 as a type's index (`tag Pass.shown`, `nOf aTag`) | closed, at `Pass.shown`, `aTag` | closed | open (accepted by reading `nOf`'s body) |
| a record (`keep Tally.emptyIs`) | closed | closed | closed |
| the field read (SW-8071) | closed, at `Tally.yesesIs` | closed if fields count | open |
| source 2 (`inside byComputing`) | **open** | closed | closed |
| **Refuses that is ordinary** | a proof outside that uses such a lemma (§8) | `aTag.n`, `aTag == aTag`, a list of them; every proof and statement that meets one | none found, at the price below |
| **Needs built** | `abstract_ext` widened; a memo; the message | a test in `rename`; the namespace in reach; the message | the walk, plus §5's two pieces |

"Closed" under A and C is [inferred] from where each probe's term comes from; under D
it is [run]. C alone refuses ordinary programs because, with source 1 open, types
that show `Token` are everywhere a value such as `aTag` goes. **A and C together**
have neither problem: A leaves no visible type that shows the representation, so C
only ever meets source 2.

**What D costs that A and C don't.** D must decide, for each place a constructor
turns up, whether the program computes it there. The lane tried three answers. By
the parameter's type alone, `aTag.n` is refused (the record's own accessor is handed
`Token`) [run]. By reading the callee's body, a call's fate depends on a body in
another file, which the check cache does not track. By type with an exception for a
type's generated functions, the exception needs a table that doesn't exist (§5).
And "is this argument a proof" needs the binder types that only the kernel has (§5).
A and C ask a simpler question: does this term appear at all.

## 4. What other systems do

| System | Where it refuses | The sentence relied on [cited] |
|---|---|---|
| **OCaml**, sealing by a signature [O] | at the source: the signature has no constructor to mention, and types hold no terms, so no statement can show one [inferred] | "Restricting the Fifo structure to this signature results in another view of the Fifo structure where the make function is not accessible and the actual representation of queues is hidden" |
| **Lean 4**, the module system [L1] | at the source, as A, an error at the declaration | "A public constant's type may only refer to public names." And B: "If a public definition is not exposed, then it cannot be unfolded in contexts that only have access to the public scope." |
| **Lean 4**, `private` [L2] | the name | "it is not accessible outside the module in which it is defined" |
| **Lean 4**, `@[irreducible]` [L3] | nowhere: a hint | the attributes "are used by the elaborator to control which definitions tactics like `simp`" unfold; "they do not affect the kernel" |
| **Agda**, `abstract` [A] | at the source, as B and for signatures as A | "Outside of abstract blocks, abstract definitions do not reduce, they are treated as postulates"; "Abstract data types do not expose their constructors."; inside the block they reduce "but not while checking their type signatures" |
| **Rocq**, `Module N : SIG` [R1] | at the source | from the manual's example only: after it, `Print N.x` shows `*** [ N.x : N.T ]` with no body and `N.y` is "not a defined object" |
| **Rocq**, private inductive types [R2] | at the use, late, as D | "Reducing definitions from the inductive's module can expose `match` constructs to unification, which may result in invalid proof terms." "Errors from such terms are delayed until proof completion (i.e. on the Qed)." |

Three of the four seal at the source, and Lean's module system states A in a
sentence. Rocq's private inductives are the one design that checks the finished
term, and its manual documents our leak's cousin as a known rough edge. None of the
pages says what its unifier does with a hidden constructor; C has no cited
precedent.

## 5. The two pieces D would need, costed

Only if D were chosen; estimates are agent time.

- **A table of what a type's declaration generated.** Accessors of a record are
  recorded (`tables.records[d].projections`); derived `==`, `Show`, update lemmas
  and the rest are known only by their names (`Tagged.%decide`) [checked:
  `after_data`, `lib.rs`]. A table from definition to generating type, filled there
  and carried in the namespace's interface: about 90 minutes and two builds, with a
  cache format bump and its pins. It would also let `abstract_field` stop matching
  on paths, which is worth a ticket whatever is decided here.
- **A kernel entry that checks a group and returns before entering it.**
  `check::define_group` checks and installs in one call [checked: `core/check.rs`,
  `install_group`]. A hook between the two gives the walk the kernel's own proof
  marks and puts the kernel's error first: about 45 minutes, a `docs/core.md`
  paragraph, and a kernel review.

## 6. The field read (SW-8071)

`peek tally (Tally.yesesIs tally)` gets `tally.yes` through an unknown. Under A it is
the same rule and the same code: `Tally.yesesIs` shows a field, so it is the home's
own. Under C a field read of a hidden type is refused in a solution as a constructor
is. Under D it is a second walk with its own exceptions, since `x == y` may rightly
compute to a field read. One rule for both is the main reason to prefer A with C.

## 7. Recommendation and first cut

**Recommendation: A and C. The rule, as the `E-ABSTRACT` page would say it:**
outside an abstract type's home its representation appears in no term. It can't be
written; a declaration whose statement shows it can't be named; and the checker
won't work a value out to it.

**First cut: A alone.** It closes all ten routes, the record and the field read,
with a check of the same kind as every other `E-ABSTRACT`: at a name, by the type
of what is named.

1. Widen `abstract_ext` to any declaration and to constructors: its type holds a
   hidden constructor, a projection, or a record's accessor (from
   `records[d].projections`, not from its name). Memoised by definition.
2. The message, at the name: "`Pass.shown` states `Pass`'s representation
   (`Token`), so it can be used only inside `Home`"; for a value or a constructor,
   that the home states the type with a function it exports (`Tagged Pass.make`).
3. Keep the two example projects, with the accept side's proofs moved or dropped as
   §8 decides; `docs/syntax.md` and the `E-ABSTRACT` page get the paragraph above.

About 45 minutes and one build. Nothing in it is thrown away by C, which is a
second lane: the test in `rename`, an `E-ABSTRACT` in place of "can't work out
`pass`", and the `Vault` probe as its example; about 45 minutes and one build. The
walk at `a494b1631f`, without its body reading, is worth keeping as an audit that
reports any hidden constructor in a body outside its home: with A and C in place it
should find none, and a hit is a compiler bug, not a message for a user.

**Counted so far.** In the six library files with abstract types, no signature shows
a hidden constructor; ten of 282 theorem statements read a hidden field, all in
`BiMap`, none named outside `BiMap.sw` [checked, by grep over signatures]. The
lane's counting build found no hidden constructor or field read in any body outside
its home, over 13 library files, 62 examples and 6 AoC days [run, earlier in the
lane]. So A should refuse nothing in the repo; the real count is A's first build.

**Not looked at.** A lemma that `auto` or a search finds without its being named
must be skipped outside the home too; whether `auto` can fill a data argument, or a
parameter's default, with a hidden value (SW-8071 lists both); the shared field
accessors of a data type that isn't a record, which `abstract_field` knows only by
path today, so the first cut would miss a statement that reads one until §5's table
exists.

## 8. Questions for Matt

**Question for Matt: may a proof outside the home use a lemma that shows the
representation?** Today it may: a theorem in `Out` can rewrite with `Pass.shown`.
Under A it may not, in a proof or a program: someone writing an abstract type can
rely on "nothing outside depends on my fields or constructors, proofs included",
and what is refused is naming such a lemma, value or constructor outside. Allowing
proofs is possible, but then a theorem outside can state the representation in its
own type, and the flag must follow every such theorem and every definition of a
proposition that unfolds to one. **Recommendation: refuse in proofs too.** It is
what the page already says ("used only through the functions and lemmas the home
declares" is read as lemmas stated with its functions), what `T.ext` does, and what
Lean's modules do.

**Question for Matt: source 2, the `Vault` program: refuse it, and in proofs too?**
Under C the checker stops working out an unknown when the only answer is a hidden
value, anywhere, since the unifier doesn't know whether it is solving for a proof.
Someone writing an abstract type can then rely on instances not giving its fields
away; what is refused is a call whose implicit argument can only be a hidden value,
with a message saying so. The other way to close it is to seal the home's instances
as its `def`s are, which is a change to D3868 and makes `==` on an abstract type
stuck in proofs outside. **Recommendation: C, as a second lane after A.**

## 9. What the compiler fills in by itself (added after A was built)

A, built as in §7, refuses one ordinary project, `docs/reviews/library-loans`: its
author's lemma `openOfMeans` states `(Sql.is book).on (.book)`, can't be used
again, and the message talks of a `Genuine` the author never saw. **[run]** here
means `final-A` (the rule) against `base-45` (main without it).

**Which fillings show a constructor.** Each row is a lemma stated outside the home and
then used there [run]:

| The statement holds | What is in it | With A |
|---|---|---|
| a field section, `(.owner: FieldOf Parcel Text).at = "owner"`, or `ownerColumn: Column (.owner)` | the raw constructor, `Genuine.Checked` | **refused** |
| a field's default, `({ seat = 1 }: Ticket).seat = 1` with `pass := Token` | the name `Ticket.pass%default` | used |
| a parameter's default, `Pass.useOr n` | folded too [inferred: A passes it] | used |
| an instance (`Entry.entry`), a derived `==`, an `auto` proof, `Secret.of t`, `Bag.fromList [1, 2]` | names of functions and instances | used |

A text literal is used too; `Text` and `Bytes` aren't abstract [checked]. So of
what was tried the section is alone: it is the one place that writes the term
directly (`field_value.rs`, `stamp`) [checked].

**Is leaving the section's stamp out sound?** Yes, for a statement made outside. Its
stamp is for the steps, getter and setter of the section written there, and anyone
can already have that one: `(.owner: FieldOf Parcel Text).genuine` checks with A
[run]. Putting it on other steps is a type mismatch [run]. A stamp copied from a lemma
over any `Box a` is the same field's for each `a` [run on `base-45`].
`Genuine.then` is sealed, and joins only stamps one already has [checked]. But only
the checker's comparison of types guards this: the constructor carries no index, so
the kernel would take it for any steps [inferred].

It is **not** sound for every statement. With a stand-in, `abstract type Stamp
(n: Nat) = | Checked`, and `grab` as in §1, on `base-45` [run]:

```
theorem Stamp.oneShown: … (Checked: Stamp 1) …            -- in the home
theorem Stamp.anyShown ∀ (n: Nat): … (Checked: Stamp n) …  -- in the home
def a: Stamp 2 := grab Stamp.oneShown                      -- refused: type mismatch
def b: Stamp 2 := grab (Stamp.anyShown 2)                  -- checks: a forged stamp
```

A home lemma that takes a stamp apart (`stamp = Checked`), used on `Stamp.one`,
gives a stamp for 1 and is refused for 2 [run]. std has no lemma of either kind about
`Genuine` [checked].

**How to draw the line.**

- *By the type* (`Genuine` is exempt): lets `b` through the day the home states such
  a lemma by hand. No.
- *By a mark on the term*: sound, but the mark must survive every copy and
  comparison. More than is needed.
- *By folding the stamp into a call*, `made steps get put`: worse. The checker then
  copies the function itself, and `grab` gives a stamp for any index [run].
- *By who declares the statement*: hide only declarations **of the home**. An author
  outside can't write the constructor, so what an outside statement shows was put
  there by the compiler. `b` stays refused, and so does a hand-written
  `Genuine.Checked` that a home lemma states.

**If Matt wants the rule**, it is the last: *a declaration in an abstract type's home
whose statement shows the representation can be named only there; a statement made
elsewhere is never hidden.* It is one more condition where the statement is looked
at (`shown_outside`), with the home test that exists (`sealing_home`) [inferred, not
built]. It relies on D4212 being "no": if proofs outside may use such lemmas, an
outside theorem can show the representation because its author chose to.

**The message** is then met only at a name of the home's, and should say whose lemma
it is and what to do: "`Pass.shown` is for use inside `Home` only: its statement
says what a `Pass` is made of (`Token`). Use a lemma stated with `Pass`'s functions,
or add one in `Home`." It should never name a type the author didn't write. If the
rule stayed as built, it would have to say: "`openOfMeans` states the field `.book`
directly; name the condition with a `def` and state the lemma with that".

**What it leaves open.** Source 2 inside an outside statement: a theorem about
`inside byComputing` (§2) holds `Token` as its implicit argument, and A as built
refuses to name that theorem [run]; the narrower rule would allow it [inferred]. The
program can already take the key directly, so nothing new leaks, but only C closes
it: **the narrower rule makes C more needed.** And a parameter's default can be
copied, with A too [run]: from an outside lemma `Pass.useOr n = Pass.useOr n`,
`grab` hands out the `Token` the home gave only to its own function. That is a value
the home made, but didn't offer; a ticket of its own.

**For the review to attack:** that the compiler, source 2 and the home's own
statements are the only ways a constructor gets into an outside statement.

## Sources

Fetched 24 December 2026. Not confirmed: the Lean reference's own definition of
`@[irreducible]`, `seal` and `unseal` (the page was too long for the fetch; [L3] is
the API page's sentence); any text in the Rocq manual that calls `Module N : SIG`
opaque (only its example was found); what Agda does with a constructor of an
abstract data type written in a signature inside the block; any system's unifier
rule for hidden constructors.

- [O] OCaml manual 5.3, "The module system", §2 Signatures: https://ocaml.org/manual/5.3/moduleexamples.html
- [L1] Lean reference, "Source Files and Modules", §5.4: https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/
- [L2] Lean reference, "Modifiers": https://lean-lang.org/doc/reference/latest/Definitions/Modifiers/
- [L3] Lean API, `Lean.ReducibilityHints`: https://lean-lang.org/doc/api/Lean/Declaration.html
- [A] Agda, "Abstract definitions": https://agda.readthedocs.io/en/latest/language/abstract-definitions.html
- [R1] Rocq 9.0 manual, "Modules": https://rocq-prover.org/doc/V9.0.0/refman/language/core/modules.html
- [R2] Rocq 9.0 manual, "Variants and the match construct": https://rocq-prover.org/doc/V9.0.0/refman/language/core/variants.html
