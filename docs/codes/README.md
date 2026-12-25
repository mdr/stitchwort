# Diagnostic codes

`stitchwort explain CODE` prints the entry for a code (`E-…` error, `W-…`
warning, `L-…` lint); `stitchwort explain --list [--json]` lists every code
with its title. The one-line table is in [core.md](../core.md#error-codes).

- `codes.txt` lists every code the compiler can emit, one per line, sorted.
  A test (`crates/cli/tests/tools/codes.rs`, `every_code_is_listed`) checks
  it against the string literals in `crates/*/src`, both ways, so a new code
  needs a line here.
- An entry is the file `CODE.md`, embedded by `crates/cli/build.rs`: adding
  one is adding a file, with no Rust to change. It has
  - a first line `# CODE: Title` (the title is what `--list` shows),
  - what the code means, in two or three sentences,
  - optionally a minimal example that gives exactly that code, in a block
    ` ```sw broken `, and the fixed version in ` ```sw fixed `, which checks
    clean. The test `entry_examples_check` runs both with `check`; a
    warning's broken example has to succeed, giving just that warning.
    A lint (`L-…`) checks clean, since `check` doesn't fail on one, so its
    broken example is run with `stitchwort lint`, which has to report just
    that code (`check` still has to succeed on it), and its fixed example
    lints without that code.
- A code with a line in `codes.txt` and no file prints "no explanation yet".

## Adding a lint or an attribute

What each touches, and what tells you that you forgot it. "Nothing" means that
no test or build does: look for yourself. An attribute that comes with an error
or a lint of its own needs those lines too.

| For | File | Forgotten, you find out by |
|---|---|---|
| a lint | `crates/elab/src/lint.rs`: the `L-NAME` constant, its entry in `LINTS`, the call that runs it (`lints_found`, or `module.rs` for one that reads checked terms), and `unnecessary()` if the editor should fade the code | not in `LINTS`: `@[allow "name"]` says there's no such lint. Not faded: nothing |
| a lint | `crates/elab/src/lint_<name>.rs`, and its `mod` line in `lib.rs` | the build |
| a lint with a fix (`fix: Some(…)`) | `crates/driver/src/fixes.rs`: the edit for its code | nothing: `stitchwort lint --fix=name --dry-run FILE` changes nothing |
| an attribute | `crates/elab/src/attributes.rs`: its `Spec` in `REGISTRY` (name, targets, argument, doc), and where its value is read (`DefinitionAttributes`, used in `lib.rs`); a mark such as `@[json]` is in `marks.rs`, or declared in std with `@[mark]` | not in `REGISTRY`: `E-ATTRIBUTE-UNKNOWN`. Accepted and never read: nothing |
| an attribute remembered for other files | `crates/elab/src/state/tables.rs`: a table, in each function that lists them | a table left out of a function: the build |
| the same | `crates/driver/tests/projects/check_cache/digest.rs`: a test that removing the attribute checks its users again | nothing |
| any new code | `docs/codes/codes.txt`, one sorted line; an `E-` or `W-` code also in the table of `docs/core.md` | `codes::every_code_is_listed` (cli, `tools`); for the table, nothing |
| any new code | `docs/codes/CODE.md`, the entry described above | a lint's: `codes::every_lint_and_attribute_is_documented` (cli, `tools`); another code's, nothing: `stitchwort explain --list` says "(no explanation yet)". Its examples are run by `codes::entry_examples_check` |
| both | `docs/syntax.md`: a row in the table of "Lints" (its level, and "faded") or of "Attributes", and for an attribute the bullet "Nowhere else", which says what each may be written on | no row: `codes::every_lint_and_attribute_is_documented`; the level, "faded" and the bullet: nothing |
| a lint | `crates/cli/tests/running/snapshots/running__examples__reject__lint-allow-unknown.snap` and `…projects__reject__config-unknown-lint.snap`, which list every lint | the rejected examples: `task snap:examples NAME=lint-allow-unknown,config-unknown-lint,attribute-unknown` records all four |
| an attribute, a mark declared in std too | `…reject__attribute-unknown.snap` and `…reject__attribute-unknown-namespace.snap`, which list every attribute | the same |
| both | `examples/accept/` (a lint's starts `-- expect-warning: L-NAME`) and `examples/reject/`, with their snapshots; and the examples, guide chapters, std and projects where a new lint now fires | a changed snapshot of an example, or the guide's quotations; in std and the projects, nothing: `stitchwort lint` |
