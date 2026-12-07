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
