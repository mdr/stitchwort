# A definition that hides a name from `import N (..)`

**Status:** SW-6327 (SW-6323's finding F3). The rule is unchanged; the note
described under "Done" is implemented. Labels: [measured] was run in a
probe, [checked] was read in the docs or code, [inferred] is reasoning.

## Reproduction

Two namespaces in one project [measured, release build of `fbcbe056d`]:

```sw
namespace P.Lib

def helper (n: Nat): Nat := n + n
```

```sw
namespace P.A

import P.Lib (..)

def twice (n: Nat): Nat := helper n

theorem twiceTwo: twice 2 = 4 := byComputing
```

`check P.Lib P.A` passes. Appending `def helper (n: Nat): Nat := 0` to the
end of `P.A`'s file, with nothing above it changed:

- `twiceTwo` fails with `E-REFL` ("computing the left side gives `0`"), and
  before this change no message mentioned `helper`.
- The other way round, `theorem twiceZero: twice 2 = 0 := byComputing`
  fails before the append and checks after it, with no message at all.
- `test "twice" := twice 2 == 4` passes before and fails after, under
  `stitchwort test`, with only `left: 0, right: 4`.
- With `import P.Lib (helper)` instead of `(..)`, the import is
  `E-IMPORT-CLASH` ("defined here, which would hide the import").

## The rule as documented

- A short name is resolved by level: local binders, then the namespace's
  own declarations (any file), then names imported by name, then `(..)`
  imports, then the default names; "a higher level hides lower ones without
  a warning" (namespaces.md §4.4; projects.md "Importing everything";
  syntax.md "A short name"; guide 06) [checked].
- `(..)` was designed to come in below everything a file declares or names,
  "so it never hides anything an explicit import or the file declares"
  (namespaces.md, "Import everything") [checked].
- A named import that a declaration of the file would hide is
  `E-IMPORT-CLASH`, "since the import can only be a mistake"
  (namespaces.md §4.4, `docs/codes/E-IMPORT-CLASH.md`). A `(..)` import
  can't be a mistake in that way: it was written for the other names
  [checked].
- Top-level declarations can come in any order, and every top-level name is
  visible throughout the namespace (syntax.md, "Declarations can be written
  in any order"). So a later definition *does* change what an earlier one
  means: names are resolved against the whole namespace, not top-down. That
  is the same for any hiding, including a file's own `def length` hiding the
  prelude's [checked].
- **D3671** (Matt, 17 Nov 2026, SW-3732's ticket): "local definitions win
  (incl. the namespace's other files) over (..) imports; no standing
  warning ('a warning is something you should be able to action'); a type
  error involving a shadowed name says which hid which". SW-3732 added that
  note to `E-TYPE-MISMATCH` at the use itself
  (`examples/projects/reject/hidden-import-mismatch`) [checked].

So the behaviour is intended. What F3 found is a gap in D3671's "errors say
which hid which": the error here is `E-REFL`, on a theorem that never
mentions `helper`, so the note didn't fire [checked, measured].

## Options

- **(a) `E-IMPORT-CLASH` for `(..)` too.** Refuses programs accepted today
  (Matt's, D3688-style). It also makes `(..)` fragile: a library namespace
  that adds a name breaks every importer that already declares it, the
  problem glob imports are ranked low to avoid (namespaces.md cites Rust's
  globs and Scala's wildcard level) [inferred]. Not recommended.
- **(b) A warning at the hiding definition** (say `W-DEF-HIDES`). Accepts the
  same programs, but D3671 ruled out a standing warning, for a reason that
  still holds: there is no way to act on it when the hiding is meant except
  renaming, since there is no `import N (..) hiding (x)` (listed as a later
  feature in namespaces.md) [checked]. A warning paired with a `hiding`
  clause would be actionable; that is a language change, Matt's.
- **(c) The local definition counts only from its position on.** Changes the
  meaning of current programs and contradicts order-free top-level
  declarations, which mutual recursion and "`main` first, helpers below"
  rely on [inferred]. Not recommended.
- **(d) Finish D3671's note.** Any error in a declaration that uses a hiding
  definition, directly or through other declarations of the namespace,
  ends with a note saying which hid which. Accepts and refuses the same
  programs; the orchestrator's call under D3671 [inferred].

**Recommendation: (d), done here; keep D3671 otherwise.** The theorem that
turns false now says why. What stays silent: a theorem that the new
definition makes *true* (it is a true statement about the program as now
written, so nothing unsound has happened), and a test failure reported by
the test runner [measured]. If that proves to bite, the actionable fix is
(b) together with a `hiding` clause, as one design.

## Done

`Elaborator::note_hidden_imports` (`crates/elab/src/module.rs`): when a
declaration fails with an error about meaning (not an unknown name, a parse
error, a failed dependency, a duplicate, an ambiguity or an import error),
it walks the namespace's dependency graph (`ItemInfo::deps`, breadth first,
not dot-notation guesses) from the failed declaration, and for each use of a
declaration that hides an import in the user's file (`hidden_by`, SW-3732's
lookup, at the import and `(..)` levels) adds a note, at most three, nearest
first:

```
Note 4: `twice` uses `helper`: `helper` here means `App.helper`, which hides
`Lib.helper` (from an `import … (..)`); write the full name for the other
```

A use in the failed declaration itself gets SW-3732's note alone, which is
not repeated where the type mismatch already has it. Example:
`examples/projects/reject/hidden-import-theorem`.

## D question (only if the orchestrator wants D3671 reopened)

**D-next: Should a definition that hides a name from `import N (..)` warn,
with a new `import N (..) hiding (x)` to silence it?** [rec: no, not now]
*The problem:* adding `def helper` anywhere in a namespace silently changes
what earlier, unchanged definitions call when they used the `helper` an
`(..)` import brought. A theorem that becomes false now says why (SW-6327);
one that becomes true, and a test that starts failing, still say nothing.
*The change:* a warning at the new definition naming the import it hides,
and a `hiding (helper)` clause on `(..)` imports to say it is meant, which
makes the warning actionable (D3671's reason for refusing one).
*What it should do:* no program refused; files that hide on purpose add one
`hiding` clause each (how many in `aoc/` and `games/rogue` is not measured).
