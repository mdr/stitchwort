# SW-7686: calling a function one namespace adds to another's type

24 December 2026, at `e0ad09c5bc`. Probes only; nothing in the compiler was
changed. The probe projects were three namespaces: `A` declares `type Route =
{ n: Nat }`; `B` (`import A (Route)`) declares `def Route.on (r: Route): Nat`,
`Route.plus (r: Route) (k: Nat)` and `Route.make (n: Nat): Route`; each `C`
uses them under one set of imports.

**Outcome (the same day):** option (a) was chosen. The message fixes of §6
are built on this branch, with the reject projects
`extension-path-not-imported`, `extension-type-from-extender` and
`extension-type-not-imported`; the messages quoted below are the ones from
before them. Option (b) is filed separately, not built.

## The short answer

The rule for this already exists, was decided (extending-types.md option (c),
and D4077 for the named import), and the code follows it: **`B`'s `Route.on`
is seen only in `B` and in files that write `import B (..)` or `import B
(Route.on)`.** With either import the ticket's program checks, in every form
(`Route.on x`, `x.on`, the pipe, the section). The ticket's two errors come
from imports that don't bring the extension:

- `import Routing.Patterns (Link, Pattern)`: other names from the extender.
  `Route.on` is `E-UNKNOWN-NAME`, "no function `on` in `Routing.Base.Route`",
  **with no note saying where it lives**. The dot call's error
  (`E-UNKNOWN-FIELD`) has that note; the path's doesn't.
- `import Routing.Patterns (Route)` beside `import Routing.Base (Route)`:
  the first is read as importing the *namespace* `Routing.Patterns.Route` as
  a qualifier, which then collides with the type on every `Route.f`:
  `E-AMBIGUOUS`, advising `Routing.Base.Route.on` (which doesn't exist) or
  the full name.

So this is two wrong messages, three stale sentences in the docs, and one
question about what `import B (Route)` should mean.

## 1. Reproduction

On a copy of `docs/proposals/routing`, with a mistake file that writes
`[Route.on Get "/parcels/{id:Nat}" (id => …)]`:

| Imports | Result |
|---|---|
| `Routing.Base (…, Route)`, `Routing.Patterns (Link, Pattern)` | `E-UNKNOWN-NAME`: no function `on` in `Routing.Base.Route` (no note) |
| the same with `Routing.Patterns (Link, Pattern, Route)` | `E-AMBIGUOUS`: `Route.on` could mean `Routing.Base.Route.on` or `Routing.Patterns.Route.on` |
| the same with `Routing.Patterns (Link, Pattern, Route.on)` | checks |

The small project. Columns: `Route.on x`; the dot forms (`x.on`, `x |> .on`,
`xs.map (.on)`, which always agree); `x.plus 2`; `Route.make 3` and
`Route.plus x 2`; `B.Route.on x`. The parameter is typed `A.Route` throughout.

| `C` imports | `Route.on x` | `x.on`, pipe, section | `x.plus 2` | `Route.make 3`, `Route.plus x 2` | `B.Route.on x` |
|---|---|---|---|---|---|
| nothing | M1 | M3 | M3 | M1 | ok |
| `A (Route)` or `A (..)` | M2 | M3 | M3 | M2 | ok |
| `B (..)` | **M1** | ok | ok | **M1** | ok |
| `B (Route.on)` | **M1** | ok | M3 | M1 | ok |
| `B (Route)` | **ok** | **M3** | **M3** | **ok** | ok |
| `B (other)` | M1 | M3 | M3 | M1 | ok |
| `A (Route)`, `B (other)` (the ticket) | M2 | M3 | M3 | M2 | ok |
| `A (Route)`, `B (..)` | ok | ok | ok | ok | ok |
| `A (..)`, `B (..)` | ok | ok | ok | ok | ok |
| `A (Route)`, `B (Route.on, Route.plus, Route.make)` | ok | ok | ok | ok | ok |
| `A (Route)`, `B (Route.on as go)` | M2 | M3 | M3 | M2 | ok |
| `A (Route)`, `B (Route)` (the ticket's second) | M4 | M3 | M3 | M4 | ok |
| `A (Route)`, `B (Route.on)`, `B (Route)` | **M4** | ok | M3 | M4 | ok |

The messages:

- **M1** `[E-UNKNOWN-NAME] unknown name `Route.on``, label "not in scope",
  no note. (`Route` itself isn't in scope: `A` isn't imported.)
- **M2** `[E-UNKNOWN-NAME] no function `on` in `A.Route``, label "`A.Route`
  has no `on`", note "did you mean `n` or `own`?". Nothing about `B`.
- **M3** `[E-UNKNOWN-FIELD] `A.Route` has no field or function `on``, with
  "Note 3: `B` adds `Route.on`; import just it with `import B (Route.on)`,
  or all of `B` with `import B (..)`" and the fix `try: add `import B
  (Route.on)``. This one is right.
- **M4** `[E-AMBIGUOUS] `Route.on` could mean `A.Route.on` or `B.Route.on``,
  label "write `A.Route.on` or `B.Route.on` in full", note "`Route` here
  could be `A.Route` or the namespace `B.Route` (imported by name); an
  imported namespace never hides another meaning, so write the full name, or
  import only one `Route`". `A.Route.on` doesn't exist. In the same file
  `def typed (x: Route)` checks: alone, `Route` is the type.

Other cases:

- **`B` itself**: all forms check. **`A` itself** (a second file of
  namespace `A`): `r.on` is M3 without the note about `B`, and `Route.on r`
  is M2. Right by the rule (`A` can't import `B`: a cycle), and the note is
  rightly withheld.
- **A real clash, `A` has its own `Route.on`**: `[E-EXTENSION-CLASH] `A.Route`
  already has a `on`` at `B`'s definition, note "`A.Route.on` is declared in
  namespace A, and a type's own functions come first: give this one another
  name". ("a `on`" is a small grammar slip.)
- **Two extenders, `B` and `B2`, both add `Route.on`**, and `C` imports
  both, by `(..)`, by name, or one each: `Route.on x` is `[E-AMBIGUOUS]
  `Route.on` could mean `B.Route.on` or `B2.Route.on``, and `x.on` is
  `[E-AMBIGUOUS] `x.on` could mean …`, note "both come in through `(..)`
  imports; write the one you mean in full, e.g. `B.Route.on x …`". The note
  says `(..)` even when both were imported by name. `import B (Route.on)`
  with `import B2 (Route.on as on2)` checks; `import B (..)` with `import B2
  (other2)` checks (B's); a namespace with its own `Route.on` and `import B
  (..)` checks (its own wins).
- **An instance added in `B`** (`instance Route.instShow: Show Route`):
  `[E-INSTANCE-ORPHAN] `Show Route` must be declared in `Std` (which owns
  `Show`) or `A` (which owns `A.Route`)`. So instances can't be added from a
  third namespace at all; they are found by type, from the type's or the
  interface's own namespace, which is always loaded wherever the type is, and
  need no import.
- **Std**: the library's types can't be added to by a project
  (`E-STD-NAMESPACE`), and inside std a `def T.f` goes straight into `T`'s
  namespace (`visible_extension` answers nothing while the prelude loads). So
  std has no case of this.
- `stitchwort doc` on the probe project only searches what checked, so it
  wasn't a cheap probe here; the editor's completion after a dot lists the
  type's own members first and then visible extensions
  (`crates/lsp/src/complete.rs`, `member_items`). Not run.

## 2. The rule in the docs

- `docs/projects.md`, "Namespaces": "It belongs to the namespace that wrote
  it: its full name is `Aoc.Year2025.Day02.Range.invalid`. `range.invalid`
  and `Range.invalid range` find it only in that namespace's own files and
  in files that import that namespace with `(..)`, or import the extension
  by name … Imports aren't passed on, and importing other names doesn't
  bring extensions. … The type's own namespace, other namespaces and `Std`
  don't see it, whatever else the command loaded; the full name works
  anywhere." And: "A namespace's own extension comes before an imported one.
  Two imported extensions of the same name are `E-AMBIGUOUS` where one is
  used."
- `docs/syntax.md`, "Namespaces and imports": "**`import P (Grid.probe)`**
  imports one extension …: `x.probe` and `Grid.probe x` find it in this
  file, and nothing else of `P` comes in … `import P (..)` brings all of
  `P`'s extensions."
- `docs/proposals/extending-types.md` §6 (the decision): "**Seen by:** the
  extending namespace's own files, and files that import it with `(..)`.
  Direct imports only" and "**Qualified names agree with dot notation:** in
  Proofs, `Grid.probe grid` means what `grid.probe` means; the full name …
  works anywhere".
- `docs/syntax.md`, same section, on the namespace item: "**An import item
  may be a namespace** …: the item makes its last name a qualifier for that
  namespace and brings none of the names in it … if its name also means
  something else here … each use is `E-AMBIGUOUS`".

## 3. The rule in the code

- `crates/elab/src/scope.rs`, `Elaborator::visible_extension`: the file's
  own namespace's extension of the target key first; else those of the
  namespaces the file imports with `(..)`, plus those it imports by name
  (`Scope.extenders`, per file); two are `Extension::Ambiguous`.
- A path `T.f`: `scope.rs`, in the qualified-name resolver (the loop "The
  longest prefix that names a declaration"): the type's own `T.f`, then
  `visible_extension`. An unknown one becomes `no_member` (M2), which has
  near-miss suggestions and no look at extenders.
- A dot call: `crates/elab/src/dot.rs`, `find_in_view`, at each head of the
  receiver's type: a local method, the type's own `T.f`, then
  `visible_extension`. Its error adds the note from
  `Elaborator::hidden_extenders` ("`B` adds `Route.on`; import …"), which
  already leaves out namespaces the file couldn't import.
- Declaring one: `scope.rs`, `extension_target` and `check_extension`
  (`E-EXTENSION-CLASH`, `E-FOREIGN-NAMESPACE`).
- The check cache: an extension is seen only through an import of its
  namespace, which is an edge of the project graph, and lookups are recorded
  as `Ask::Extensions` and `Ask::Extenders`; so `C`'s entry knows about `B`.
  Read, not tested.

## 4. Where docs and code differ

1. **`import B (Route)` breaks "qualified names agree with dot notation".**
   `B` declares no `Route`, so the item is read as the namespace
   `B.Route`. Then `Route.on x` checks and `x.on` doesn't (row `B (Route)`),
   and with `A`'s `Route` also imported every `Route.f` is ambiguous, even
   when `B (Route.on)` is imported too (last row). No doc describes this
   case.
2. **With the extension imported but not the type** (`B (..)` or `B
   (Route.on)` alone), `x.on` checks and `Route.on x` is M1, though
   `projects.md` and `syntax.md` say both find it. Reasonable (the word
   `Route` isn't in scope), but the message doesn't say to import `Route`
   from `A`.
3. **Stale sentences** that give `(..)` as the only way, written before
   D4077: `docs/syntax.md` "A type owns a namespace" ("`grid.probe` finds it
   only in `P.Spec` and in files that `import P.Spec (..)`") and
   `docs/guide/06-namespaces-and-library.md` ("in files that `import
   Shop.Tests (..)`, nowhere else").
4. **`docs/syntax.md`, `unused-import`**: "a project namespace's `import`
   none of whose names is used (it makes the file depend on that namespace,
   whose instances and extensions come with it)". Extensions don't come with
   an import of other names (`projects.md` says so, and row `A (Route)`, `B
   (other)` shows it), and instances can't be declared there at all.
5. The dot call's ambiguity note says "both come in through `(..)` imports"
   for named imports too.

## 5. What should happen

The existing rule answers the ticket's first case and I would keep it. The
open part is `import B (Route)`.

**(a) Keep the rule; fix the messages and docs (recommended, no decision
needed).** A dot call and a `T.f` path see the type's own functions, then
extensions of namespaces the file imports with `(..)` or by `T.f`. Nothing
that checks today changes; no hashes move; the cache is unaffected. See §6.

**(b) Also: `import B (Route)`, where `B` declares no `Route` and adds
functions to a `Route` it imports, brings all of `B`'s functions on `Route`**
(to `x.on` and `Route.on x` alike), instead of making `Route` a qualifier
for `B.Route`. It is what the author of the ticket's second program meant,
it reads as "B's part of Route", and it sits between one function and
`(..)`. `Route.on` then means the type's own if it has one (it can't have
both: `E-EXTENSION-CLASH`), else `B`'s; two such imports with the same
function are ambiguous at the use, as now. Cost: I found no file in `aoc/`,
`games/rogue`, `tools/fmt` or `examples/` that imports an extended type's
name from its extender (0, by a grep heuristic over imports), so nothing
changes meaning; programs like the `B (Route)` row keep their path calls and
gain the dot calls; the ambiguous rows become programs. Name resolution
only: no terms or hashes move. The self-hosted formatter needs nothing (the
import's syntax is unchanged). Recommended.

**(c) Any import from `B` brings `B`'s extensions** (the ticket's first
program would check as written). Simpler to explain in one way ("import
anything from B and its methods come too"), and it is what the
`unused-import` sentence already claims. But a file that takes one helper
from `B` would get every function `B` adds to every type, and a later
extension in a namespace imported by name could turn a working call into an
ambiguity; extending-types.md chose direct, explicit visibility to avoid
that. Not recommended.

**(d) Extensions seen wherever the type is, once loaded** (Lean's way).
Rejected in extending-types.md §4: whether a file checks would depend on
which namespaces the command loaded, and the check cache would be wrong.

**(e) Only the type's own namespace may add functions** (an error at `B`'s
definition). This undoes a shipped feature: by the same heuristic `aoc/` has
about 307 such definitions in 31 namespaces and `tools/fmt` about 410 in 55
(Spec, Proofs and Tests namespaces adding to the program's types), reached
through about 89 and 490 `(..)` imports, and 7 imports by name in
`tools/fmt`. Not recommended.

Whose decisions: (b), (c), (d) and (e) change what an import or a name
means, so they are Matt's; (a), and the wording of every message, are
details.

**The one question.** D?: should `import B (Route)`, where `B` declares no
`Route` of its own but adds functions to an imported `Route`, bring `B`'s
functions on `Route` (for `Route.on` and `x.on`), instead of today's
qualifier that clashes with the type? [rec: yes; nothing that checks today
changes]

## 6. The message fixes, which can go ahead of any decision

1. **`no_member` (`scope.rs`), M2**: add the dot call's note and fix, from
   `hidden_extenders` of the target key: "`Routing.Patterns` adds
   `Route.on`; import just it with `import Routing.Patterns (Route.on)`, or
   all of `Routing.Patterns` with `import Routing.Patterns (..)`", and `try:
   add `import Routing.Patterns (Route.on)``. Test: a reject project with
   the ticket's first imports, expecting the note.
2. **The `E-AMBIGUOUS` for a type against an imported namespace of the same
   name, M4**: list only meanings that exist (drop `A.Route.on`), and where
   the namespace is another's additions to that type, say so: "`import B
   (Route)` makes `Route` a qualifier for the functions `B` adds; to call
   them as `Route.on` and `x.on`, write `import B (Route.on)` or `import B
   (..)` instead". If (b) is accepted this message goes away.
3. **M1 where an extension of that name is visible but its type's name
   isn't** (`B (..)` alone): note "`Route` is `A.Route`: add `import A
   (Route)`".
4. The dot call's ambiguity note: "both are imported here" in place of "both
   come in through `(..)` imports". `E-EXTENSION-CLASH`: "already has an
   `on`" or "already has `on`".
5. Docs: bring the three sentences in §4 (3 and 4) into line with
   `projects.md`, and add the `B (Route)` case to `syntax.md` whichever way
   (b) goes.

## What wasn't done

- No compiler change, no test run. The counts in §5 are from grep and awk
  over definitions and imports (a `def T.f` whose `T` is declared in another
  namespace of the same project), not from the compiler: read them as rough.
- The check cache's behaviour was read from the code, not exercised.
- `stitchwort doc`, `goal` and the LSP weren't probed.
