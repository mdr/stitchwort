# Local methods: a qualified local definition, used with dot calls

**Status:** design note, 11 December 2026 (SW-6574, asked for by the AoC
session). Waiting for Matt's decisions D4040 to D4043. Code references
checked at `b3c19b8a0`.

## 1. The problem

A helper that only makes sense in one place, and reads best as a dot call,
has to be a top-level method today, or a plain local function called the
other way round:

```
def Board.getCandidateShapes (board: Board) (position: Position): Set Shape := match board.grid.at position with
  | Some (Trace shape) => Set.singleton shape
  | _ =>
    def Shape.fitsHere (shape: Shape): Bool :=
      shape.ends.all (direction => (board.findUnobstructedNeighbour position direction).isSome)
    Shape.all.filter (.fitsHere)
```

`fitsHere` uses `board` and `position`, so as a top-level `Shape.fitsHere`
it would need both passed in, and would sit in `Shape`'s namespace for
every file to see. Today the local version is refused:

```
[E-LOCAL-DEFINITION] Error: a local definition's name can't be qualified: `Shape.big`
 │ Note: give it a short name
```

(checked with the release binary on a scratch project). The parser already
reads it, and both formatters print it unchanged (`stitchwort fmt --check`
passes); the refusal is one check in `crates/elab/src/local.rs`, `define`.

## 2. Why the rule is there

No decision behind it. The local-definitions design
([syntax-conveniences.md §3](syntax-conveniences.md#3-local-definitions-in-blocks-was-where-clauses),
18 October 2026, and draft 2's `where` list in §3.1 before it) lists "a
qualified name (`go.x`, `Std.go`)" among the forms not allowed, with
`type`, `ability` and `import`: review finding 7 asked for an explicit list
of what a block may hold, rather than "anything allowed at top level", and
qualified names went on the "not yet" side. Commit `5f4bb81e6` (step 5)
built that list. What made it the safe default then:

- a local definition's key is `owner.name` (`sumTo.go`), and §3.6
  deliberately keeps helpers **out of dot notation** ("Helpers are never
  found by dot notation"), so a qualified local name would have had
  nothing to mean;
- adding to another namespace's type was itself refused until
  [extending-types.md](extending-types.md) (28 October 2026, option (c)).

So it is a deferral, not a reasoned exclusion, and extending-types has
since settled the harder questions (who sees an added `T.f`, and what wins
on a clash).

## 3. The questions

**How dot calls find it.** A dot call `shape.fitsHere` walks the
type-head view of `shape`'s type (`dot.rs`, `find_in_view`): at each head
`T` it looks up `T.fitsHere` in the type's namespace, then in the visible
extensions. A section `.fitsHere` goes the same way once its argument's
type is known. A local method adds one look, **first at each head**: the
local methods in scope (lexically, as for any local definition: the lines
below it in its block, and its group) whose qualifier resolved to `T`. A
qualified call `Shape.fitsHere shape` inside the block means the same, as
extending-types requires ("qualified names agree with dot notation").
*Recommendation:* exactly this; scoping is the existing top-down block
scope, nothing new.

**Clashes.**

| Case | Recommendation | Why |
|---|---|---|
| `Shape` already has `fitsHere` (its own, or an extension the file sees) | error at the local `def` (D4041) | extending-types' rule: "the type's own function always wins, and a clash is an error where the extension is declared". Shadowing would make `shape.fitsHere` mean two things in one file, silently |
| Two arms each define `Shape.fitsHere` | `E-DUPLICATE`, as for two `go`s today | local names are unique within a definition (§3.1, decision 2); SW-6567's `%2` copies of one arm checked in several cases still apply |
| `Shape.fitsHere` and a plain local `fitsHere` in one body | allowed | different keys (`owner.Shape.fitsHere`, `owner.fitsHere`), different spellings at use |
| A type from another project namespace | allowed | the method is seen only in its block, so extending-types' visibility worries don't arise |
| A library type (`def List.pairsUp …`) | allowed (D4042) | `Std` is closed to top-level additions so that a library addition can't collide with a user's `List.sum` across files; a local one is seen by its block only, and a later library `List.pairsUp` gives a loud error at the local `def`, fixed by renaming one line |
| A type parameter (`a.f`) | can't be written | a lowercase qualifier isn't one token; finding it would need instance-style dispatch, out of scope |
| A qualifier that isn't a type (`Geometry.f`) | `E-LOCAL-DEFINITION`, "a local definition's qualifier must be a type" | no dot call could ever find it |

**The lifted name.** `Board.getCandidateShapes.Shape.fitsHere`, keeping the
qualifier so it can't meet a plain local `fitsHere`. From outside it can't
be written today: `count.Shape.big` is `E-PARSE` ("expected a field name
after `.`"). *Recommendation (D4043):* keep it nameable only inside its
block, like a proof's local definitions (D3736), rather than change the
parser; a fact wanted outside belongs to a top-level method.
*Reopened (SW-6886):* a proof of AoC 2026 day 10 needed a fact about one, so
the parser now reads `total.Shape.score` after a lowercase name (a field
whose qualified name starts uppercase), and it names the lifted definition
as `total.go` does.

**Proofs and hashes.** Nothing new: it is lifted like any local definition
(captures first, `board` and `position` here), its equations are
`…Shape.fitsHere.eq1`, and a `theorem` later in the same block can state
`shape.fitsHere = …` through the existing retry (`with_local_retries`), as
long as it doesn't call its owner. The enclosing definition's hash changes
only for programs that use the feature; every program that checks today is
untouched, since the change only turns an error into a program.

**Formatters and docs.** No grammar change: both parsers already read a
qualified local name, and slice 1 has no blocks, so `tools/fmt`'s proofs
are untouched (D3688, D3704). The guide's local-definitions section
(`docs/guide/04-functions.md`), `docs/syntax.md` "Local definitions" and
`docs/codes/E-LOCAL-DEFINITION.md` get a paragraph and an example each.

## 4. Other languages

- **Kotlin** has local extension functions, and they come before top-level
  and imported ones, but after the type's own members. Its spec lists, for
  `e.f`: "1. Non-extension member callables named `f` of type `T`; 2.
  Extension callables named `f` … in the current scope and its
  upwards-linked scopes, ordered by the size of the scope (smallest first)"
  ([Kotlin spec, overload resolution](https://kotlinlang.org/spec/overload-resolution.html)).
  On a clash the member wins silently: "the member function takes
  precedence" ([Kotlin docs, extensions](https://kotlinlang.org/docs/extensions.html)).
- **Scala 3** tries extension methods only when `m` "is not a member of
  e", and one is eligible when "visible under a simple name, by being
  defined or inherited or imported in a scope enclosing the reference"
  ([Scala 3 reference, extension methods](https://docs.scala-lang.org/scala3/reference/contextual/extension-methods.html)),
  which includes a block.
- **Lean 4** has no term-level local method. `where` and `let rec` helpers
  "are lifted out of their context, introducing parameters for captured
  free variables as necessary"
  ([Lean reference, recursive definitions](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/)),
  named after their owner (`partialExec.small`, per Mario Carneiro on
  [Zulip](https://leanprover-community.github.io/archive/stream/270676-lean4/topic/Where.20clause.20in.20inductive.html);
  the reference itself doesn't state the naming). Dot notation finds a
  name only "when a namespace corresponds to a type's name"
  ([Lean reference, namespaces and sections](https://lean-lang.org/doc/reference/latest/Namespaces-and-Sections/)),
  and `local` instances and notation last to the end of a `section`, not a
  term ("A `section`/`end` pair delimits the scope of … `local`
  commands", same page).

All three let the type's own function win. Stitchwort's difference is the
one extending-types already chose: an error where the local method is
declared, instead of a silent preference.

## 5. Recommendation and outline

Allow it, on any named type, seen only in its block, an error on any clash
with what `x.f` already finds, not nameable from outside.

1. `local.rs`, `define`: instead of refusing a qualified name, resolve the
   qualifier to a type head as a top-level `def T.f` does; refuse a
   non-type; check for a clash with `T.f` and visible extensions; key
   `owner.T.f`.
2. The context (`Ctx`): a scoped list of local methods (type key, name,
   binding), pushed where `bind_local` binds the name and dropped with it.
3. `dot.rs`, `find_in_view`: at each `Step::Head`, the local methods
   before the namespace look; qualified `T.f` in name lookup likewise.
4. `module::local_refs` ignores dot references (`Ref::Dot(..) => None`):
   a group's members calling each other as `.f` need those edges for the
   group's components.
5. Printer labels show `shape.fitsHere`; messages name it `Shape.fitsHere`.
6. Tests: an accept example (dot call, section, qualified call, an arm
   checked in several cases, a lemma in the block) and rejects with
   snapshots (clash with the type's own, non-type qualifier, named from
   outside). Docs as in §3.

Size: one Opus lane (dot lookup is core language, D2506), about **1 to
1.5 hours** of agent time, estimated from SW-6567 (the multi-case copies,
one lane in `local.rs`) and extending-types' lookup step, both of similar
reach.

## 6. Decisions for Matt

- **D4040: allow local methods?** A `def Shape.fitsHere` inside a body,
  usable as `shape.fitsHere` and `.fitsHere` on the lines below it, and
  nowhere else. It lets a one-place helper that uses the surrounding
  values read as a method without becoming a top-level function every file
  sees. [rec: yes]
- **D4041: what if the type already has a `fitsHere`?** Refuse the local
  one where it's declared ("`Shape` already has `fitsHere`; rename this
  one"), rather than let it quietly take over inside its block (or quietly
  lose, as in Kotlin). Same rule as adding functions to another
  namespace's type. [rec: refuse, an error at the local `def`]
- **D4042: on library types too?** Allow `def List.pairsUp …` inside a
  body, though a top-level one is refused. It is seen only in its block,
  so it can't collide with other files; if the library later gains
  `List.pairsUp`, the local one becomes an error at its own line. [rec: yes]
- **D4043: nameable from outside?** Keep a local method usable only in
  its block (as a proof's local definitions already are), rather than
  change the parser so `getCandidateShapes.Shape.fitsHere` can be written
  from elsewhere. Anything worth naming outside should be a top-level
  method. [rec: only in its block]
