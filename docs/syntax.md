# Surface syntax (implemented subset)

**Status:** describes `crates/syntax` as of 1 November 2026. DESIGN.md §4 shows the intended language. Not yet implemented: anonymous record types and functions over any record with a field (records stages 3 and 4) and a `case` expression.

## Crib for probe files

For a lane writing a small fixture or probe project. Each example below is a whole file in [`syntax-crib/`](syntax-crib/), linked as "checked: …": the `guide::the_syntax_crib_examples_check_and_are_linked` test checks every one (a file in `syntax-crib/reject/` with `-- expect-error: CODE` on its first line must fail with that code), so the crib can't drift from the compiler. Where a bullet has no link (the project layout, shell commands, `STITCHWORT_DUMP_IR`, and the sections below the crib), it was probed by hand once and isn't tested:

- **Project:** a folder with `stitchwort.yaml` (`sources: [src]`) and `src/Probe/Types.sw`, `src/Probe/Main.sw`. Each file starts `namespace Probe.Types` (without it: `E-NO-NAMESPACE`); `namespace` comes first and the `import` lines follow it (an import above it is `E-NAMESPACE-NOT-FIRST`). From the folder: `/path/to/target/release/stitchwort check Probe.Types Probe.Main`, and `stitchwort test Probe.Main`. A namespace can't be called `Main` (`E-NAMESPACE-RESERVED`); use e.g. `Probe` or `Demo`.
- **A program that prints:** save as `a.sw` and run `stitchwort run a.sw` (a file with a `namespace` line and a `main` needs no project). Every line below was run:

  ```
  namespace Probe

  import Std (Array)

  def main(): {IO} () :=
    let n := 3 + 4
    let xs := [1, 2, 3]
    let arr := Array.replicate 5 0
    IO.print "n = ${n}"
    IO.print "xs = ${xs}"
    IO.print "arr = ${arr.toList}"
  ```

  (Checked: [print.sw](syntax-crib/print.sw), and [array-no-import.sw](syntax-crib/reject/array-no-import.sw) for the `E-UNKNOWN-NAME`.) It prints `n = 7`, `xs = [1, 2, 3]` and `arr = [0, 0, 0, 0, 0]`. `"${e}"` interpolates any value with a `Show` instance (a `Nat`, a list); an `Array` needs `.toList` to print, as here. `Array.replicate n x` is an array of `n` copies of `x` and needs `import Std (Array)` (`E-UNKNOWN-NAME` without it); `a.set i x` and `a.get i` work on it. For measuring such a probe, see [testing.md](testing.md), "Measuring a probe".
- **Imports:** `import Std (Show)` before `Show.fromText`; a std lemma needs its type's import even where the type name resolves without one (`Nat.mulOne` needs `import Std (Nat)`); `import Probe.Types (Q2, MkQ2, two)` across files; `IO.print "hi"` in full (or `import Std.IO (print)`). Checked: [imports.sw](syntax-crib/imports.sw); an import above the namespace line: [namespace-first.sw](syntax-crib/reject/namespace-first.sw).
- **Names that need `import Std (…)`** (each is `E-UNKNOWN-NAME` or `E-ABILITY` without it, and the note says which import): `Fail` (`def f: {Fail} Nat`, `import Std (Fail)`); `byDecision` and `auto` as proof terms (`theorem t: 3 + 4 = 7 := byDecision`, `import Std (byDecision)`; `import Std (auto)`); a qualified `Text.length "abc"` or `List.length [1]` or `Function.compose g f`, with `import Std (Text)`, `(List)`, `(Function)`. A dot call (`t.length`, `xs.length`) and the `auto` in an `[auto h: P]` binder need none. Checked: [fail-import.sw](syntax-crib/fail-import.sw) and [fail-no-import.sw](syntax-crib/reject/fail-no-import.sw), [by-decision.sw](syntax-crib/by-decision.sw) and [by-decision-no-import.sw](syntax-crib/reject/by-decision-no-import.sw), [imports.sw](syntax-crib/imports.sw) and [function-no-import.sw](syntax-crib/reject/function-no-import.sw).
- **Reserved words** can't be names (`E-PARSE`, "`opaque` is a keyword, so it can't be used as a name"): `opaque`, `with`, `cases`, `byFacts`, `test` (`def test: Nat := 1`, `def f (with: Nat)`). A namespace can't be `Main` (`E-NAMESPACE-RESERVED`), as above; name a helper `testCase` or `check1`, not `test`. Checked: [reserved-word.sw](syntax-crib/reject/reserved-word.sw), [namespace-main.sw](syntax-crib/reject/namespace-main.sw).
- **Declarations:** `test "name" := e`; `def main(): {IO} () := IO.print "hi"`; a type is `type Q2 = | MkQ2 (n: Nat) | MkQ3` or `type Pt = { x: Nat, y: Nat }`; an instance is `instance Pt.instShow: Show Pt := Show.fromText (p => "(${p.x}, ${p.y})")`. Checked: [declarations.sw](syntax-crib/declarations.sw).
- **Text patterns:** a text literal is an arm, and `"-" ++ rest` matches a prefix and binds the rest: `def kind (t: Text): Nat` with `match t with`, then arms `| "def" => 1`, `| "-" ++ rest => 2` and `| _ => 0`. Checked: [text-patterns.sw](syntax-crib/text-patterns.sw).
- **A decision procedure for a proposition:** `def Small (n: Nat): Prop := n < 10` and `instance decSmall (n: Nat): Decidable (Small n) := { holds = n < 10, sound = h => h, complete = h => h }` (`import Std (Nat, Decidable, byDecision)`) make `theorem t: Small 3 := byDecision` check. (`holds` is a `Bool` test; a test written with another function than the one stated by an `@[reading]` theorem warns `W-DECISION-TEST`.) Checked: [decidable.sw](syntax-crib/decidable.sw).
- **`opaque def`** hides a body from the checker: `opaque def secret (n: Nat): Nat := n + 1` runs and has the type `Nat -> Nat`, but `theorem t: secret 1 = 2 := byComputing` is `E-REFL`, with the note to put `unfolding Probe.secret` on a line after the theorem's statement and before its `:=` (checked), or rewrite with `Probe.secret.unfold` ([Opaque definitions](#opaque-definitions)). Checked: [opaque.sw](syntax-crib/opaque.sw), [opaque-refl.sw](syntax-crib/reject/opaque-refl.sw).
- **A reject example's first line** is `-- expect-error: E-TYPE-MISMATCH` (then `namespace Probe`, and the failing definition): `check` still reports the error as usual; the line is read by the examples tests ([examples/README.md](../examples/README.md)). **`stitchwort.yaml`** takes `sources: [src]` and not `name:` (`E-PROJECT-CONFIG`: "unknown key `name`; the known keys are `sources`, `audit`, `check` and `lint`").
- **Keep a probe function out of line:** `STITCHWORT_DUMP_IR=Probe.bump stitchwort run a.sw` prints globals only, and the optimiser inlines a small non-recursive function into its caller (printing nothing), so make the function under test recursive, e.g. `def bump (n: Nat) (acc: Nat): Nat` that matches `n`, with `| 0 => acc` and `| Succ k => bump k (acc + 2)`, called from `main`.
- **Implicits:** `def head [a: Type] (xs: List a) (d: a): a := match xs with`, then `| [x, ..rest] => x` and `| [] => d`. Checked: [patterns.sw](syntax-crib/patterns.sw) (also the clauses and `Succ` patterns below).
- **Clauses:** `def Q2.val: Q2 -> Nat` then `| MkQ2 w => w` and `| MkQ3 => 5`; with two parameters, `def pick: Nat -> Q2 -> Nat` then `| x, MkQ2 w => 5` and `| x, MkQ3 => x`. A body written as arms needs an argument after the colon, so naming them all, `def pick (x: Nat) (q: Q2): Nat` then the same arms, is `E-ARITY` ("arms need an argument after the colon to match") ([Definitions in detail](#definitions-in-detail)). Checked: [clause-arity.sw](syntax-crib/reject/clause-arity.sw).
- **Successor patterns:** match `Succ n`, never `n + 1` (a pattern can't be arithmetic): `def pred2: Nat -> Nat` then `| Succ n => n` and `| 0 => 0`. `| m + 1 => m` is `E-PARSE`, with a note saying to write `Succ n`. Checked: [plus-pattern.sw](syntax-crib/reject/plus-pattern.sw).
- **`match` arms must be indented further than the `match` line's block:** after `def f (n: Nat): Nat :=` and a new line, write `  match n with` and its arms at four spaces, `    | 0 => 1` and `    | Succ k => k`; arms at the `match`'s own column are `E-PARSE` ("at or left of the enclosing block's column ... indent them"). The same holds for a `match` that ends a `let` block (`let a := 1`, then `match n with` and arms indented under it). A `match` on the `def` line, `:= match n with`, takes arms on the next lines at two spaces (`  | 0 => 1`). A clause body (`def h: Nat -> Nat` then `  | 0 => 1`) needs no `match`. Checked: [match-indent.sw](syntax-crib/match-indent.sw), [match-dedent.sw](syntax-crib/reject/match-dedent.sw).
- **Mutual recursion needs no block** (there is no `mutual … end`): two top-level definitions that call each other, `def isEven (n: Nat): Bool :=` with `match n with`, `| 0 => True`, `| Succ m => isOdd m`, and `def isOdd` the same with `False` and `isEven m`, written in either order. Checked: [mutual.sw](syntax-crib/mutual.sw).
- **Termination of a restart:** every recursive call must make some argument smaller in one order that holds for all calls. `| Succ k, _ => go k (b + 1)` beside `| 0, Succ j => go 0 j` is `E-TERMINATION`: the first call makes `b` bigger, so the second's smaller `b` doesn't count. `| Succ k, _ => go k b` beside `| 0, Succ j => go j j` is accepted (the restart resets `a` while `b` shrinks). Checked: [termination-restart.sw](syntax-crib/reject/termination-restart.sw), [termination-ok.sw](syntax-crib/termination-ok.sw).
- **Lambdas:** `n => n + 1` and `(n: Nat) => n + 1`; there is no `\n =>` (`unexpected character`).
- **Booleans and proofs:** `True`, `False`; `theorem t: two 2 = 4 := byComputing`; `byComputing` also proves `Unit`, and a goal that computes to it (`examples/accept/by-computing-unit.sw`); `rfl` doesn't exist (`E-UNKNOWN-NAME`). `≠` is a proposition, which `byComputing` can't prove (`E-TYPE-MISMATCH`); to test an inequality by computing, write `theorem t: (3 == 4) = False := byComputing`. Checked: [proofs.sw](syntax-crib/proofs.sw) (also lambdas, `Both`, `Witness`, `.flipped` below), [no-rfl.sw](syntax-crib/reject/no-rfl.sw), [neq-computing.sw](syntax-crib/reject/neq-computing.sw).
- **Conjunction and existence:** `Both hp hq` proves `p ∧ q`; `h.left` and `h.right` (also `And.left h`, `And.right h`) take it apart. `Witness x proof` proves `∃ (x: a) => P x`; take it apart with `Exists.elim h (x px => …)`. `import Std (Exists)` for `Witness` and `Exists.elim`. Over a collection: `∀ (x ∈ xs) => P` (proved by `x mem => …`) and `∃ (x ∈ xs) => P` (proved by `(x, mem, p)`); the type, if needed, goes inside: `∀ ((x: Int) ∈ xs) => P`; several names share one range, `∀ (a b ∈ xs) => P` (proved by `a am b bm => …`). `xs` is anything `x ∈ xs` takes: a list, a `NonEmptyList` (`NonEmptyList.Mem`), a set, a map's keys, a bag or a bimap's keys.
- **Flipping an equation:** `h.flipped` turns `h: a = b` into `b = a`; `Eq.flipped h` is the same function, and needs `import Std (Eq)`.
- **Equal records with a dependent proof field:** `T.ext` is generated for a record whose proof fields are any propositions about its data (D4187), so use it. Where there is none (the library's own records; a proof field whose type mentions an earlier proof field), match both records, then move the proof along the data's equality `same: ca = cb` with `J (cb' e => ∀ (q: Proof cb') => ({ data = ca, proof = pa }: T) = { data = cb', proof = q })`, base case `q => byComputing` (`Eq.subst` with that motive gave `E-TYPE-MISMATCH` in a probe); the result applied to `pb` closes the goal. Bind that result with `let` before applying it: `J m b p q` is a `J` with four arguments (`E-ARITY`), brackets or not. `Bag.sameCounts` in std is the model.
- **Pairs:** `(a, b)` is a `Pair a b`; its fields are `.fst` and `.snd` (or `Pair.fst`, `Pair.snd`).
- **Record eta** (`theorem Pt.eta (p: Pt): { x = p.x, y = p.y } = p := byComputing`; checked, with pairs and lists, in [data.sw](syntax-crib/data.sw)) holds for every one-constructor, non-recursive type with a field that isn't a proof: a type declared with braces, a pair (`(p.fst, p.snd) = p`), or `type Wrap = | MkWrap (n: Nat)` (`MkWrap w.n = w`), all by `byComputing`.
- **Lists:** `[1, 2]`, `[x, ..xs]`, `[]`; an item there only when `c` holds is `[a, if c => x, b]`, and a comprehension's results joined in among others `[a, for x in xs => f x, b]`; `..` also spreads an `Option`, `Set`, `Map` (pairs), `NonEmptyList` and any type with a `ToList` instance. Where a `NonEmptyList` or a `Vec` is expected, brackets build and match one ("`NonEmptyList` brackets", "`Vec` brackets").
- **Diagnostic codes:** every diagnostic starts with its code, `[E-TYPE-MISMATCH]`. `stitchwort explain E-TYPE-MISMATCH` prints what it means with an example that gives it and the fixed one; `stitchwort explain --list [--json]` lists every code ([`docs/codes/`](codes/README.md), SW-5442).

## Where to add syntax (for contributors)

The parser (`crates/syntax/src/parser.rs` and `parser/`) decides only how
tokens group, and records each construct as a mark in the lossless tree
(`tree.rs`: a `NodeKind` for it, and a mark where the construct ends). The
meaning is in `crates/syntax/src/lower/`: one function per node kind builds
the compiler's tree (`ast.rs`), expands shorthand, and makes checks that need
the grouped form, such as a parameter named twice. A new construct is a
`NodeKind` and its mark in the parser, then its lowering; the formatter
(`crates/fmt`) reads the lossless tree, so it needs a rule too. The rules for
errors and the stack are in the module doc of `lower.rs`, and the design is
in [proposals/syntax-tree-lowering.md](proposals/syntax-tree-lowering.md).
`stitchwort dev tree --spans PATHS` checks that every span the lowering gives
the compiler's tree is a node or a token of the lossless tree, which finds a
construct the parser forgot to mark.

## Layout

Interim rule, until the full layout specification (DESIGN.md §14):

- A declaration starts at column 0.
- Every following line that's indented continues it.
- Tabs aren't allowed. A lone `\r` (an old-Mac line ending, with no LF after it) is whitespace, not a line break: it's skipped like a space, so the tokens either side stay on one logical line. `--` starts a comment that runs to the end of the line. The `--|` lines of a run of comments above a declaration are its doc; plain `--` lines are notes for maintainers ([Doc comments](#doc-comments)).
- Names are ASCII: letters, digits, `_` and `'`, starting with a letter or `_`. A numeral ends before a `'`, so `1'}'` is the number `1` then the character literal `'}'`, not a name with a prime. Other characters are fine in text, characters and comments, but `def café` is an error ("unexpected character"). A character that shows as nothing or as a plain space, such as a no-break space pasted from the web, is named by its code point: "unexpected character U+00A0 NO-BREAK SPACE", with the note to type a plain space or delete it. That includes format characters such as U+2061 (FUNCTION APPLICATION) and tag characters, which show as nothing.
- **ASCII is the base syntax, with a fixed set of Unicode spellings of operators** (D1200): `∈` `∉` `→` `↔` `∧` `∨` `¬` `≤` `≥` `≠` `∃` `∀` `←` `∘` for `in` `!in` `->` `<->` `&&` `||` `!` `<=` `>=` `!=` `exists` `forall` `<-` `<<`. Each is exactly the token its ASCII form is (`<-` is two, `<` and `-` written together, which `←` stands for), so meaning, precedence, errors and hashes are the same either way, and the two mix freely. The exceptions are the set operators `⊆` `⊇` `∪` `∩`, which have no ASCII spelling (D3932): the ASCII way to say `a ⊆ b` is `forall (x in a) => x in b`, or the test `a.isSubset b`, and to say `a ∪ b` or `a ∩ b`, the function (`a.union b`, `a.intersect b`). Any other symbol from logic or mathematics (`∖`, `≡`, `λ`, `⇒` …) is an error saying what to write instead, or that it isn't supported. See [Logic notation](#logic-notation-in--and-exists).
- **Blocks.** An expression that starts on a new line is a block: each line at that line's column is a statement, and lines indented further continue it. A statement is `let x := e` (or `let x: T := e`), binding `x` for the following lines, `let x <- e`, binding what the `Option`, `Result` or other monad `e` holds ([below](#let-p---e-steps-through-option-and-result)), or an expression run for its effects, whose value is dropped. The last line is the result. A statement line that performs no effects does nothing, so it warns (`W-NO-EFFECT`, D1702): a parser named but not called (`shortNumber` for `shortNumber()`, with the note "call it: `shortNumber()`"), a function missing its argument (`char` for `char ','`), `x + 1`, or `list.map f` written as if it changed `list`. A line whose value is dropped but which performs something, such as `shortNumber()` read only to skip a number, doesn't warn, nor does a `()` line, a `handle`, or a line whose type isn't known yet where it's checked (a call of a parameter whose type later lines settle). A call of an effect-polymorphic function (`List.map`) warns only when its callbacks perform nothing. The standard library has no such lines: a library file with one doesn't check (`examples/accept/no-effect-line.sw`). A `let` may hold a proof as well as data, and later lines know its value: after `let p := n`, `p` *is* `n` to the checker, so `Nat.leAddRight p 1` proves `n <= n + 1` ([proposals/let.md](proposals/let.md)). A `match` or local definition after a `let` knows it too, and a recursive call on `let r := rest` is as small as `rest`. The value is computed once when the program runs, before the lines after it; a proof or a type isn't computed at all (as for a proof parameter). Messages may show the value where you wrote the name. A `let` performs only what its right-hand side does: binding an effectful function performs nothing until it's called. A `let` whose right-hand side performs an operation (`let k := ask()`) is opaque: its value isn't known until the program runs. A line at the block's column straight after a line ending in an operator (such as `->`) continues that line. So does a line at the block's column (or further in) that *starts* with an infix operator that no expression begins with, as if the operator ended the line above: `&&` `||` `->` `<->` `=` `==` `!=` `<` `<=` `>` `>=` `+` `++` `*` `/` `%` `<<` `>>` `!in` and their Unicode spellings (`∧ ∨ → ↔ ≠ ≤ ≥ ∘ ∉`), `⊆` `⊇` `∪` `∩`, as well as `|>` (above). `-` and `!` can begin an expression (negation), and `in` ends a `let` or a `rewrite` target, so at the block's column they are left as they were: `-y` is a new statement (`examples/accept/leading-operator-lines.sw`). An operator line left of the block's column is an error that names its column and the block's (in the spelling written, `∧` or `&&`). The alternatives of a `match` that ends a block must be indented further than the block's column (`examples/accept/match-arms-indented-in-let-block.sw`): a `|` at the column starts a new statement, and the error says to indent them (`examples/reject/match-arms-at-block-column.sw`).
- **An expression `let`** (D1425, D1453). `(let x := e; body)` binds `x` for `body` where a block's line would be awkward: inside brackets, as an argument, or in a one-line definition. It is `let x := e` followed by `body`, with the same tree as the block form, so everything above applies unchanged: later parts know the value, it may bind a proof, `let x: T := e` and patterns work, and a refutable pattern is `E-LET-REFUTABLE`. The `;` ends the value and is required; `in` can't be the separator because it is membership, so in `(let found := x in xs; found)` the value is `x in xs`. A `let` is a whole expression, like a lambda: after `:=`, `=>`, `then`, `else`, an opening bracket or a comma, or at the start of a block line (where `let x := e; body` on one line is the same as two lines). As an argument, an operand or a `|>` stage it needs brackets, and its body runs as far as an expression can, so `(let x := 1; x) + 2` needs the brackets. The only other use of `;` is a sequence, below. A missing `;` or body is `E-PARSE` (`examples/accept/let-expression.sw`, `examples/reject/let-expression-missing-*.sw`).
- **A sequence** (SW-888, D1700). `(a; b)` runs `a`, then gives `b`'s value. It is the block lines `a` and `b` on one line, with the same tree, so it means exactly what they mean: `a` runs first, with its effects, and its value is dropped whatever its type, as a block line's is (`(1; 2)` is `2`). An `a` that performs no effects warns, as such a block line does (`W-NO-EFFECT`, above): `(char; nat())`, with `char` missing its argument, and `(1; 2)`. One that performs and gives a value, such as `(nat(); char ',')`, doesn't. A chain `a; b; c` is three lines, and `let` mixes in on either side: `(let x := e; a; b)` and `(a; let x := e; b)`. It goes where an expression `let` goes, and binds the same way: looser than everything else, so `f a; g b` is `(f a); (g b)`, `a |> f; b` is `(a |> f); b`, `a; b |> f` is `a; (b |> f)`, and after `=>`, `then`, `else` or an arm's `=>` the rest of the expression is the sequence (`x => a; b` is `x => (a; b)`, and in `if c then a; b else d; e` each branch is a sequence). As an argument or an operand it needs brackets: `Mul (text "mul("; nat()) (char ','; nat())`. It ends at a comma or a closing bracket, so `(a; b, c)` is the pair `((a; b), c)` and `[a; b, c]` has two items. A `;` straight after a `let`'s value starts the `let`'s body, also when the value ends in a lambda or an `if`: in `(let f := x => x + 1; f 2)` the body is `f 2`, and a sequence as the value needs brackets, `(let x := (a; b); x)`. A `;` needs an expression after it: `(a;)`, or a `;` ending a block's line, is `E-PARSE`, since block lines need nothing between them (`examples/accept/sequence-expression.sw`, `examples/reject/sequence-*.sw`).
- **Checking past a syntax error** (docs/proposals/syntax-error-recovery.md, stage S1). In a `def` or `theorem` whose header parsed, an operand, a `let`'s value or the body itself that runs out at the end of its line (or of the declaration) is a gap: `E-PARSE` is reported there, and the rest of the block is parsed and checked as written, so the definition's other errors are reported too. An error the body can't go on from (a stray `)`, an unclosed bracket) skips the rest of the body, which is checked as a gap. A gap fits any type and is never reported on: no `E-TYPE-MISMATCH`, unsolved type or open goal for it, nor for an error that only shows a type the gap left unknown. Such a definition is never admitted, so no kernel term or hash is made from it, and others that use it see only its statement. `def f: Nat :=` with nothing after it is a definition with a missing body, not a primitive. A header, a type, a test or an instance that doesn't parse fails whole, as before (`examples/reject/recover-*.sw`).
- **`if` across lines.** `then` and `else` may start a line, even at the block's own column (where any other token would start a new statement), as long as they're indented at least as far as the line the `if` is on. So `if c then a` / `else if d then b` / `else e` on separate lines, all lined up, is one expression. A nested `if` takes the closest `else`. An `else` further left than its `if`'s line is an error that says so.

## Style

Whitespace around `:` doesn't matter to the parser: `(n : Nat)`, `(n: Nat)` and `(n:Nat)` are the same binder. The house style is `x: T`, with no space before the colon and one after, as in Scala and TypeScript: `(n: Nat)`, `[a: Type]`, `{ lo: Nat }`, `def f (n: Nat): Nat`, `def x: Nat := 1`, `let x: T := e`, `(e: T)`, `match h: e with`, `if h: P then …`. `:=` has a space on both sides. A call with no arguments is written `f()`, with no space before the `()`. **`name()` with no space is a call**, and it is a single atom, so it is one argument: `parseTurns IO.readAllLines()` is `parseTurns (IO.readAllLines())`, `f x()` is `f (x())`, and `f().x` is `(f()).x`: dot notation applies to the result of the call (`IO.readAll().lines`, `f().g y`). With a space, `f ()` is the ordinary application to the unit, so `f x ()` is `f x ()` and `f ().x` is `f (().x)`. The compiler's messages and printed types use the house style.

## Doc comments

A declaration's **doc** is the comment above it (docs/proposals/documentation.md; stage 1a, SW-1018). No syntax is new: `--|` is a `--` comment, and the compiler ignores both. Tools read the text when they show it: `stitchwort search` prints a one-line summary under each result, `check --index` gives each symbol its `doc`, `summary` and `docMarker`, `stitchwort doc NAME` prints the full doc with the declaration's examples and theorems (below), and the language server shows the full doc when you hover a name (the playground shows only the summary). Hovering an operator (`%`, `==`, `+`, `∈`, …) shows the function it calls at that use, as hovering its name would, with its doc (`a % b` on numbers is `Nat.mod`); `<`, `<=`, `>`, `>=` show the order they call (`Nat.LessThan`, or `Ord.lessThan` on other types), `++` shows `Text.append` or `List.append`, and `|>` shows the function it applies; an operator that is no function (`&&`, `=`, `..<`) shows the type of the operation and a line saying what it means (SW-5527, SW-5531). Hovering a proof keyword (`rewrite`, `arithmetic`, `algebra`, `cases`, `byFacts`, `byWalking`, `calc`, `decreasing`, `opaque`, `unfolding`), or the `repeatedly`, `at` and `<-` of a `rewrite`, shows a short hint of what it does and where the guide teaches it, and those three words are coloured as keywords by the language server's semantic tokens (only where they mean that; `at` elsewhere is a name, SW-5549); the texts are one table in `crates/driver/src/tactic_hover.rs`, and a lemma named inside the tactic keeps its own hover (SW-5548).

```
--| Keeps the `Some` results, in order.
--|
--| `f` may perform abilities, which run in list order.
-- A function of its own so the recursive call is written once.
def List.filterMap: List a → (f: a → {e} Option b) → {e} List b
```

- **What gets a doc.** A top-level declaration, from the first token of its group, so the doc goes above its attributes (`@[noReceiver]`); a comment between an attribute and its `def` is not a doc. A constructor, a record or interface field and an ability operation, when its name is on a line of its own, after at most the `|`, `,` or `{` that introduces it, and no other member is on that line. A member on the declaration's own line, or sharing a line with another (`type Pair = { first: Nat, second: Nat }`), has no doc of its own. The equations and arms of a definition have none, and neither has a trailing comment (a comment after code on its line).
- **The comment run.** The comments directly above the declaration, with no blank line between them or before the declaration. Of the comments above it, only the last such group counts; a blank line ends the run.
- **The doc.** The `--|` lines of the run, in order, each without the `--|` and the one space after it; a `--|` line with nothing after it is a paragraph break. The plain `--` lines of the run are maintainer notes: they stay out of the doc, above or below it.
- **Plain `--` comments are never docs** (SW-1044). Since the sorting pass (D2134), only `--|` lines make a doc; a `--` block above a declaration, or at the top of a file, is a maintainer note and shows nowhere. `docMarker` is therefore always `"--|"`; it is kept so the JSON doesn't change.
- **File docs.** The comment runs before a file's first declaration, other than the run attached to it, are the file's doc, joined as paragraphs: their `--|` lines (a file of only `--` comments has no file doc). A `namespace` or `import` line is not a declaration here, so every run above one is the file's. A project file's doc belongs to its `namespace` line's namespace; a std file's to its folder's (`List/Toolkit.sw` to `Std.List`), and a `core/` file's to none, since the prelude's files mix namespaces.
- **The summary** is the doc's first sentence: the first paragraph's lines joined by single spaces, up to the first `.` outside backticks that is followed by whitespace or the end (not the ones in `e.g.` and `i.e.`). One over 160 characters is cut at the last space before the 160th that is outside backticks, and ends in `…`. It is never made from the type.

Docs are read from the declaration's file as it is, when they are shown. They are not part of elaboration, hashes or the check cache's key, so editing one changes no hash. The code is `stitchwort_syntax::docs`.

### What to write

**A comment says what the code can't** (SW-1099; Matt, 2 November 2026). The standard library documents its whole API; application code comments sparingly.

**The standard library** (`crates/elab/src/std`) is written for users who won't read the implementation. Every public definition, type, interface and ability has a `--|` doc that says what the type doesn't: the result in words, edge cases (empty, zero, past the end, not found), which abilities are performed and in what order, cost when it matters, and how it differs from its neighbours. Link a property's theorem (``[`List.isDistinctIff`]``) instead of restating it. Add an example when one or two lines show it; one that needs more setup belongs in a test or a `…Example` theorem, which `stitchwort doc` prints anyway. A std doc that only restates the type is improved, not deleted. A short opening sentence that the name nearly says is fine (`--| Whether the integer is below zero.` on `Int.isNeg`), as it reads well on hover; what earns the doc its place is what follows it: stable or not, edge cases, links to the theorems about it, and the related functions a reader might be looking for (``To get just the first, use [`List.find`]``) (D2432, Matt, 5 November 2026).

- Not `--| Whether no element appears twice.` on `List.isDistinct`, which the name says, but what the type can't say: ``--| Whether no element appears twice, in O(n log n): `List.Distinct` as a `Bool` ([`List.isDistinctIff`]).``
- The edge case is the doc: ``--| The number before `n`, and 0 for 0.`` (`Nat.pred`).
- A one-line example settles what prose leaves open:

  ```
  --| The position of the first `x` in the list, counting from 0, or the list's
  --| length if `x` isn't in it: `[5, 7, 5].indexOf 5` is 0, `.indexOf 9` is 3.
  def List.indexOf [auto eq: DecEq a]: List a → (x: a) → Nat
  ```

**Application code** (`aoc/`, `games/rogue/`, `examples/`) should explain itself through clear names and types. A comment is for what they can't say: why, an invariant, units, what a `None` or a constant means, a surprising choice, the rule from the puzzle that a function implements. Never restate a name, a type or a field list. Most declarations have no doc, and that's normal. Add an example only if one or two lines show it.

- Restates the fields, so it should be deleted:

  ```
  --| Where the guard stands and which way she faces.
  type Guard = { position: Position, facing: Direction }
  ```

  So does `--| What one character of the map shows.` above `type Cell = | Floor | Obstruction | GuardStart`.
- Says why: `--| How many states the guard can be in: a walk this long has repeated one.` above `def Lab.stateCount (lab: Lab): Nat := lab.height * lab.width * 4`.
- Says what the `None` means: ``--| The positions the guard visits before leaving, or `None` if she is still on the map after `stateCount` steps, and so walks forever.`` (`Lab.patrol`).
- Gives the input format and failure, which the type `List Text → {Fail} Lab` doesn't: ``--| One line per row, all as long as the first: `.` floor, `#` an obstruction, `^` the guard. A failure names the line.`` (`parseLab`).
- A file doc covers what spans the file: the puzzle in a sentence or two, how to run it, an invariant shared by several functions (the step budget in `Aoc.Year2024.Day06`'s).

**Name a definition `main` only when it is a program entry point**: `def main(): {IO…} ()` (Matt, 9 November 2026). A value or function that a test checks, or an example shows off, is named for what it is (`finComparisons`, `topDown`), not `main`: `stitchwort run` refuses a `main` of any other type (`E-MAIN-TYPE`), and a reader takes `main` to be what runs.

**Theorems.** In application code a theorem's statement usually is its doc; give one a `--|` doc only when the statement needs help: which sentence of the spec it covers, or why a hypothesis is there. A theorem whose proof runs over about 15 lines ends its doc with its proof idea, one or two sentences: the induction, the key lemma, the invariant. Never a narration of the steps (D3657). State, don't chain (D3656): a chain of equalities or `↔` is a `calc` (`L-PROOF-CHAIN` warns on `Eq.trans` or `Iff.trans` nested two deep, on one line or several), and a `rewrite` run of more than about three rules, or one a later step depends on, passes through a typed `let` that states the fact reached ([proving-guide.md](proving-guide.md) §2, items 7 to 9). In std, a theorem whose name and statement say it all (`List.lengthAppend`) needs no doc. [proving-guide.md](proving-guide.md) §2 has the rule for proofs.

**`--` notes** are for maintainers, with the same parsimony: why the code is as it is, a workaround and its ticket, or something a reader would otherwise "fix". The note on `opaque def lcg` (`games/rogue/src/Rogue/Random.sw`) explains why it is opaque. A note should never narrate what the next lines do. Tools never show `--` notes, so anything a user needs goes in `--|`.

**Coverage** (below) is a target only for std. In application code a low "documented" figure is no problem, and a doc written to raise it is noise (SW-1100 changes the report to match).

### Examples in the library's docs

A longer example in a standard library doc is a code block: lines indented two spaces past the doc's text, after a blank `--|` line (or a fenced block, between two ```` ``` ```` lines). The `doc_examples` tests (`crates/cli/tests/tools/doc_examples.rs`, SW-7704) check them, so an example can't drift from the library:

```
--| Reading the environment.
--|
--|   import Std (Env)
--|
--|   def port (): {Env} Nat := ((Env.get "PORT").flatMap .toNat).getOr 8080
--|
--|   test "the port can be set" := Env.fixed [("PORT", "9000")] port == 9000
ability Env where
```

- **A block that starts with a declaration is checked** (`def`, `type`, `test`, `theorem`, `instance`, `ability`, `interface`, `opaque` or an attribute, after any `import` lines): it must compile as a program would write it, with the `import` lines it needs (`import Std (Fail)`, and `import Std.Fail (need)` for a short name), and its `test`s must pass. State what an example gives as a `test`, not as a bare `expr == value` line after the definitions, which doesn't parse there.
- **A block with `…` in it is a sketch**, and isn't read: something is left out. Use it for an elided body (`(options => …)`), or say what the program supplies in a comment line: ``-- … the program's own `Ask` and `quote` ``. Prefer a few more lines that make the example whole.
- **A block that starts with an expression is a sketch too**: the shape of one call, such as `Parse.loop (() => if more() then Some (item()) else None)`.
- **One library file's checked blocks are one module**, in order: a later example may use an earlier one's names, and two can't define the same name (one `main` a file). Each block still carries the imports it needs, since `stitchwort doc` shows it alone; a later block's imports are read with the first's, and repeating one is fine.
- A failure names the library file and the doc comment's own line. To run it: `nix develop -c task test:one -- -E 'package(stitchwort-cli) & binary(tools) & test(/doc_examples::/)'` (about 7 s with the library in the check cache, up to a minute without).
Only the standard library's docs are read; a project's are not. One-line examples in backticks inside a sentence aren't checked either: for those, a `test` or `…Example` theorem named after the definition is shown with it by `stitchwort doc` (below) and is checked like any other.

### Entry points

There is no annotation for an entry point: a function is one when its type can be run (SW-2561; D3452, Matt, 9 November 2026). The type is `()` to `()`, with abilities among `IO`, `Fail` and `Partial`, so exactly these five:

```
() -> ()
() -> {IO} ()
() -> {IO, Fail} ()
() -> {IO, Partial} ()
() -> {IO, Fail, Partial} ()
```

- **In a project**, `stitchwort run Shop.report` runs the function `Shop.report` by its full name, whatever it is called. A name that isn't in the project is `E-RUN-UNKNOWN` (with a "did you mean" for a near miss); a definition of any other type, such as `Nat` or `Nat → Nat`, is `E-RUN-TYPE`, which lists the five types.
- **For a file**, `stitchwort run shop.sw` runs the file's `main`, and only that: a file has no way to name another function, so put it in a project to run it. A file without a `main` is `E-NO-MAIN`, and a `main` of another type is `E-MAIN-TYPE`.
- **`main` is a convention**: the name that `run` looks for in a file, and the name to give a program's one obvious entry point. Nothing checks `main` where it is defined, so a `main` of the wrong type fails only when it is run. The rule above, to name a definition `main` only when it is an entry point, is what keeps the convention meaningful.

### Doc links

A `--|` line may link to another declaration with ``[`Name`]`` (SW-1042; docs/proposals/documentation.md §7, D2149, D2153). `Name` must be name-shaped: letters, digits, `_`, `'` and `.`, starting with a letter or `_`. Only that is a link: bare `[Name]` is not (`[x]` is list notation), and neither is prose such as ``its `[` is; its `]` `` or a plain `--` note.

```
--| Keeps the `Some` results, in order. Like [`List.map`] when `f` never gives `None`;
--| see [`List.filterMapSome`].
```

- **Resolution.** After a namespace is checked, each link in its files resolves first as the file resolves names (its imports and its namespace, so a link may point forward or at the declaration it is on). Failing that, a full name (`Std.List.filterMapSome`), a library name without `Std.` (`List.filterMapSome`) or a name in the file's own namespace resolves, whatever the file imports: a link never forces an `import`. A project namespace's names count before it is checked, so a link to another namespace doesn't depend on checking order. A type and its constructor of the same name are one link to the type. A link may name a namespace (``[`Std.List`]``).
- **`W-DOC-LINK`** is the warning for a link that names nothing, or two different things. It points at the link and, for a name that isn't there, says `did you mean` the nearest name within two edits. A namespace with errors isn't checked for links. A library file with the warning doesn't load, as for `W-REDUNDANT`, so the library has none (a test loads every file). A project only warns.
- **No dependency.** A link adds no dependency between declarations or namespaces, and the check cache's key is unchanged. The cache does not keep `W-DOC-LINK`: the warnings are worked out again after each check or replay, so one for a link into another namespace is never out of date (SW-1045). A link into a project namespace the file's namespace doesn't use counts by what that namespace's files declare (its declarations, constructors, operations, record fields and interface methods, also under a dotted name such as `Pt.Kind.Big`, and a `decreasing` definition's `unfold`), loaded or not, and so does the `did you mean` for one that names nothing: what a link means never depends on which namespaces a check loads or the order it checks them in (SW-4827, SW-4836). Equation lemmas (`f.eq2`, `f.eq2.ifTrue`) are made only when the definition is checked, so a link to one counts once that namespace is checked: a check loads it whenever it loads the namespace with the link. A link to a proof's local definition in a namespace that isn't imported always warns: local definitions are private to their proof (D3736). A plain `check` that has a namespace's entry still reports it without loading it when each of its links surely names one thing; otherwise it loads the namespace to work its links out. The warnings are the same either way.
- **`doc` and the index.** `stitchwort doc NAME --json` gives each link of a `--|` doc in `links`: `{"text", "status", "target", "file", "line"}`, in the order written, where `target` is the full name (`null` unless `status` is `"resolved"`; it can also be `"unresolved"` or `"ambiguous"`) and `file`/`line` say where it is declared (`null` for a namespace). The text output prints a link as its name and marks one that does not resolve with `(unresolved link)` after its name. `check --index` gives each symbol's doc `links`: `{"text", "target"}` with `target` `null` when it names nothing. Both read the file's `import` lines from the syntax (`import N (x)`, `import N (x as y)`, `import N (..)`), without checking, so a link that only an import makes resolve resolves there as it does in `check` (SW-1045).

### What a declaration does, `stitchwort doc`

`stitchwort doc NAME` (SW-1019; docs/proposals/documentation.md §5.3 to §5.5) shows a declaration in one place: its header as written (with the parameter names the elaborated type drops), its doc, where it is and what to import, the **examples** attached to it, and the **theorems** about it. **To find out what a function does, run it before reading the source.**

```
stitchwort doc List.filterMap                # the library, from anywhere
stitchwort doc Shape.scale                   # a project name, as `import N (..)` sees it
stitchwort doc Aoc.Common.Range.size         # or in full
stitchwort doc Option                        # a type: its constructors, then the namespace's declarations
stitchwort doc Std.List.Cons                 # a constructor, field or ability operation shows what it belongs to
stitchwort doc Aoc.Year2024.Day06            # a namespace: its file docs, then each definition, type, interface and ability with its summary
stitchwort doc Text.padLeft --theorems 0     # no check: header, doc and examples from parsing alone (about 0.2 s)
stitchwort doc List.map --json               # version 1
stitchwort doc --coverage List Vec           # how much is documented (below)
```

- **The name** is a full name, a library name without `Std.`, or a project name as `import N (..)` sees it (project namespaces are tried the way `import` does). Several matches are listed, and exit status is 2 (write one in full); none prints the names that look like it and exits 1; a name found exits 0, documented or not. A type that is also a namespace (`List`, `Option`, `Map`) prints the type first, then the namespace's listing. The project is the one found from the folder you're in, or `--project DIR`, or `FILE` instead of one; with none, the library alone.
- **Examples** (D2135, D2144): a `test` whose description is a qualified name of the declaration (`test "List.unzip"`; any suffix with two components or more counts), or starts with one and then a space, `,` or `:` (`test "Result.map, an error"`), or is its unqualified name when it is a function (a definition with a function type) and the test is in its file; and a theorem named `X.yExample`, `X.yExample2`, … for the declaration `X.y`. They are printed with their source and never run: `stitchwort test` runs the tests and `check` the theorems. A closed theorem proved by `byComputing` that merely mentions the declaration is not an example (D2145); it is among its theorems.
- **Theorems** (D2141): for a definition, the theorems whose statement mentions it (what `stitchwort search NAME --theorems` finds, but for the `…Example` theorems, which are examples), in three groups, then in search's order (fewest premises, smallest, by name): **`rewrite`**, named after it, with an equation or `Iff` whose left side is headed by it (`List.filterMapAppend`); **`named`**, the other theorems named after it (`List.memFilterMapElim`); **`other`**, the rest (`Char.toTextDigits` mentions `List.filterMap` but is about digits). "Named after" means the theorem's last name component contains the declaration's as whole camel-case words, whatever the case of the first letter. At most 8 are shown (`--theorems N`; `0` shows none and skips the check, so there is no elaborated `type` in the JSON), with the total and the `stitchwort search` command, with `--limit` set, that lists all of them. A statement is printed without the leading parameters that only later ones use. Theorems are not listed for a type, interface, ability, constructor, field, operation, theorem or instance.
- **Scope** (D2146): for a library name, the library's theorems and tests (`--project` or a file adds the project's). For a project name, the declaration's namespace and the namespaces that use it, directly or not (they import from it or write a name that resolves into it: the project's own dependency graph), and only those are checked and searched: a namespace that doesn't use it isn't looked in, or even checked. For `Aoc.Common` that is most of the project; for a day's code it is the day's own namespaces.
- **JSON** (version 1): `name`, `kind` (`definition`, `theorem`, `instance`, `type`, `interface`, `ability`, `constructor`, `field`, `operation`), `header`, `type` (absent without a check, or for a type, interface or ability), `file`, `line`, `import`, `container` (for a member), `doc`, `summary` and `docMarker` (`null` without a doc), `members` (a generated `T.ext` member also has `statement` and `generated: true`), `generated` (`true` for a generated `T.ext` report), `examples` (`kind`, `name`, `file`, `line`, `source`), `theorems` (`total`, `shown` with `name`, `type`, `statement`, `file`, `line`, `summary`, `group`, and `command`; `null` when not listed) and `warnings`; a type that is a namespace has the listing under `namespace`. A namespace is `{version, namespace, fileDocs, members}`. Several matches are `{version, matches}`, none `{version, matches: [], closest}`.
- **Cost**: the doc, summary, header and examples need only parsing (about 0.2 s, std included). The elaborated type and the theorems load the library through the check cache: for `List.filterMap` about 0.4 s warm and 6 s cold (1 November 2026, release build); a project name also checks its namespace and those that use it (18 s for `Aoc.Common.Range.size`, whose dependents are most of AoC). A project record is checked even with `--theorems 0` to list its generated `T.ext`; `doc T.ext` also checks, as `doc f.eq2` does for an equation.

**Coverage** (`stitchwort doc --coverage [NAMESPACE…] [--list] [--json]`; SW-1025, docs/proposals/documentation.md §6.2, D2138, D2148): how much is documented, per namespace, from parsing alone (no check, so about 0.3 s for all of std). The namespaces are named as `doc` names them (`List` or `Std.List`; a nested one is counted with what is in it); none given, it covers the project's namespaces inside a project, and otherwise the library, by its first component (`Std.List`, `Std.Vec`, …, and `Std` for what is directly under it) with a `total`.

- **Figures.** Definitions, types, interfaces and abilities with a doc, out of the total; the same with an example attached by name (the rules above); and **theorems** with a doc, out of their total, reported apart and never added to the first. Constructors, fields, operations, instances and generated (`%`) names aren't counted.
- **A doc that doesn't count** is one under 4 words, or one that only repeats the name (its letters and digits, ignoring case, spelled the name's: `--| fill the whole bag` on `fillTheWholeBag`). Such a declaration is listed as undocumented with the reason (`no doc`, `too short`, `repeats the name`) (the `--` of a plain comment above it is no doc, so it is listed as `no doc`).
- **Plain comments.** A `--` comment above a declaration is no doc (SW-1044), so it counts as `no doc`; the report no longer tracks `--` docs.
- **Unattached examples.** A theorem named `X.yExample` or `X.yExample2` whose `X.y` is no definition or theorem is listed, to rename, since `doc` attaches it to nothing.
- **A target for the library only** (SW-1100). The standard library is documented comprehensively, so for `Std.*` the text gives percentages and lists the undocumented declarations. Application code (aoc, the roguelike, examples, any project) is documented sparingly, and a doc must not restate the code, so for a project the text gives plain counts (`with a doc: N of M declarations`) and no list; `--list` adds the declarations without a doc that counts, headed "without a doc that counts". `--list` needs `--coverage` and changes nothing for the library or in JSON.
- **Exit status** is 0 however poor the coverage; a name that isn't a namespace is 2 (with `--coverage` every positional is a namespace).
- **JSON** (version 1): `namespaces`, each `{namespace, declarations, theorems, undocumented, undocumentedTheorems, unattachedExamples}`, and `total` (each declaration once; only with more than one namespace). Each also has `target`: true for the library, false for a project's namespaces (and for a `total` that includes one); the lists are always there. `declarations` is `{total, documented, withExample}`; `theorems` has no `withExample`. An `undocumented` entry is `{name, kind, file, line, reason}`. The text lists the undocumented declarations of the library (a project's with `--list`); the theorems' are in the JSON.

### Renaming, `stitchwort rename`

`stitchwort rename TARGET NEW-NAME` renames a local, hypothesis, function, theorem, data type, record, interface, ability, constructor, field, interface method, ability operation or namespace everywhere in the project (SW-2630, SW-5349, docs/proposals/refactoring.md). Anything in the standard library is refused.

- **TARGET** is a declaration's full name (`Shop.step`), or a position in a project file, `src/shop.sw:12:5` (line and column from 1): a declaration's name, a use of it, or a local's binder or use. **NEW-NAME** is one identifier that is not a keyword, in either case: a function, theorem or definition into `Prop` may be `Positive`. Rename has no case rule of its own, only the parser's: a local, a field and an ability's operation must be lowercase (an uppercase name where a local is bound reads as a constructor), and a type, constructor, interface, ability and namespace uppercase. A name in the other case is refused, and written with `--anyway`. A constructor is named under its type (`Shop.Shape.Circle`), a field or method under its record or interface (`Shop.Pt.x`), an operation under its ability (`Shop.Ask.ask`); a namespace by its full name (`Shop.Report`), or by a position in the path of a `namespace` or `import` line, which names the namespace up to the component there. A namespace's new name replaces its last component.
- **What follows a rename.** A type's members written after it (`Pt.sum`, `Shape.Circle`, `def Pt.sum`); a `new` type's constructor, named as the type; a field's puns, written out (`{ x }` becomes `{ across = x }`, and `{ across = x }` renamed back to `x` becomes `{ x }` again); a constructor's equations through a `match` (`unlink.eq.planned` for `Planned`); an interface's instance argument named at a call (`Area.area [area := linear]` for `Area`); and for a namespace, its files' `namespace` lines, the `import` lines that name it or a namespace under it, the names written qualified by it, and the files named after it (`src/Shop/Tools.sw` for `Shop.Tools`, or every file of a folder named after it), which move. The move is a plain one: version control sees a file deleted and one added until both are staged.
- The renamed project is checked first, and compared with the project now: new diagnostics (errors and warnings) and declarations whose meaning (content hash) changed, such as a new name that captures a global. Clean, the files are written. With problems nothing is written and they are listed. Only what can reach the renamed declaration is checked: the namespace that declares it, those that use it (directly or not) and what those use; a namespace outside that part that doesn't parse or has errors doesn't stop the rename, and the standard library's declarations are never compared, since no rename changes them (SW-5417). A data type's name and its constructors' and fields' names are part of its hash (types are nominal), so for those the renamed project is hashed with the old names put back, and every hash must be what it was. A derived `Show` prints constructors' and fields' names, so its output changes: the rename says so in a note ("a derived `Show` prints `Disc` where it printed `Circle`", and `notes` in the JSON) and allows it.
- `--anyway` writes the files even with problems, or where rename is refused but can still edit the text (a local with an uppercase name, a place it can't find, a project that can't be checked or has a file that doesn't parse), and lists them as what is left to fix by hand. `--dry-run` writes nothing and lists the edits (`file:line:column`) and the problems. `--json` prints version 1 of the result: `status` (`applied`, `applied-with-problems`, `not-applied`, `dry-run` or `refused`), `applied`, `edits` (`file`, `line`, `column`, `endLine`, `endColumn`, `newText`, from 1), `problems` (`kind` of `error`, `warning` or `changed-meaning`, with `file`, `line`, `declaration` and `message`) `overridden` (what a forced rename leaves), `notes`, `moves` (`from`, `to`) and `refusals` (`message`, `overridable`). `--project`, `--no-cache` and `--cache-dir` are as for `check`.
- **In the editor** (F2, in VS Code and the playground; the same edits and trial): `prepareRename` gives the name's range or the refusal in words; `rename` answers the `WorkspaceEdit` when the trial is clean, and otherwise an error listing the first five problems and "and N more", with `data: {"renameAnyway": true}`. The server remembers the refused plan; `workspace/executeCommand` of `stitchwort.renameAnyway` answers its edit (the playground applies it itself), and a client that advertises `window.showMessage` is also sent a `window/showMessageRequest` with a "Rename anyway" button, on which the server asks it to `workspace/applyEdit` (VS Code). Declarations whose meaning changed get the warning "meaning changed by rename: check this" until their file is edited to other text than the rename left.
- **Exit status:** 0 renamed cleanly (with `--dry-run`: would be); 1 problems found and nothing written; 2 refused or not understood (no such name, a library name, an unsupported kind (a test), a new name that is a keyword or not one identifier, a project still being checked, edits to the library), nothing written; `--anyway` overrides only a name in the wrong case for its kind, a file that does not parse and a project that cannot be checked, and a place that can't be edited; 3 written with problems or refusals left to fix (`--anyway`).
- Only the last component of a name is edited at each use, and only where the text there ends with the old name, so an import alias (`import List (map as each)`) keeps its alias.

## Declarations

```
-- Data type. The universe defaults to `Type`.
type List (a: Type): Type =
  | Nil
  | Cons (head: a) (tail: List a)

type False: Prop            -- no constructors

-- Definition: a header, then a `:=` body or arms. `a` is only used as a
-- type, so it's bound automatically as an implicit parameter: `[a: Type] -> …`.
def length: List a -> Nat
  | []        => 0
  | [x, ..xs] => Succ (length xs)

-- Implicit parameters can also be written out, and are in scope by name.
-- A theorem with explicit parameters says `∀` before them, which is only
-- spelling: `stitchwort fmt` writes it, and the term is the same without.
theorem cong ∀ (f: a -> b) [x y: a] (p: x = y): f x = f y := J (y' p' => f x = f y') byComputing p

-- A theorem's type must be a proposition
theorem zeroPlus ∀ (n: Nat): 0 + n = n := byComputing

-- A test: a runtime check, run by `stitchwort test`, that a `Bool` (or a decidable proposition, as `if` takes) is `True`; it may call `Partial` code
test "lengths add up" := length ([1] ++ [2, 3]) <= 3

-- Exported to JavaScript by `stitchwort build --js`
export def total: List Nat -> Nat
  | []        => 0
  | [x, ..xs] => x + total xs
```

`stitchwort test` also takes `--only "name"`, to run the one test of that name, and `--json`, to print the results as one JSON object (`ok`, which is false if any test failed or ran out of resources, or if `--only` or the target matched no test (also a warning, exit 1): per test `namespace`, `name`, `outcome` (`passed`, `failed` or `unfinished`), `cached`, `file`, `line`, `column`, `message`, `assuming` (what a test that ran relies on: each with the `declaration` it is in, in full, `kind`, `goal` for an open goal or `error` for a declaration with an error standing in for its statement, and the `file`, `line` and `column` of its `?` or error, as in `stitchwort audit --json`'s `openGoals`; empty when there are none), and for a failure `failure`: `{part, comparison}`, with `comparison` as `{op, left, right, difference}`) for editors: the VS Code run icons above each `test` and `main`, and its Testing panel, use them.

Without `--json`, it prints a line for each test (`✓ … ran`, `✗ … ran (…)` with why it failed, or `✗ … not run (…)` when it failed without running, such as ``not run  (it has an error (src/a.sw:15:21))``; a test that reaches an open goal standing for data ran, and stops there: ``✗ … ran  (reached `?` at src/Demo/Demo.sw:11:17 (`half` isn't written yet))``; a passing test that relies only on proofs or types with open goals runs, and its line says what it assumes, the first three names and then `and N more`: ``✓ … ran  (assuming `exercise`)``), then `N test(s): P passed, F failed (C from the cache)`, and exits 0 if no test failed or ran out of resources, or 1 otherwise (also when `--only` or the target matched no test). A declaration with an error doesn't stop the run (D3523, Matt, 11 Nov 2026): the errors are printed as `check` prints them, every test whose code uses only declarations that check runs on its merits, and a test whose code uses one with an error (directly or through what it calls) fails with ``it uses `paperLosesToScissors`, which has an error (src/01-computing.sw:140:61)`` as its reason (``it uses `f`, which depends on `g`, which has an error (…)`` when it is through another declaration), and its line says `not run`. A `def` or `theorem` whose statement checked but whose body didn't stands in for its statement, as a `?` does (D3527), so a test that only passes a broken theorem as a proof runs, and its line says so: ``✓ … ran  (assuming `doubleTwo`, which has an error (src/a.sw:9:36))`` (D3525). A failed line says what it assumed too. A statement that stands in may be false, so a test whose run casts a value along such a proof (a cast with `J`) isn't run: ``✗ … not run  (it computes with a proof, and relies on `natIsBool`, which has an error (src/a.sw:1:34))``; the same goes for a proof with a `?`. The run exits 1 whatever the tests do, and `--json` has `ok: false`, with the failed test's `message` and place; each test's `assuming` lists what it assumed, each with its `declaration`, `kind` (`goal` or `error`), `file`, `line` and `column`. A test whose own body has an error is a failed result too, so the number of tests doesn't change as errors come and go: ``✗ … not run  (it has an error (src/a.sw:15:21))``, with the error printed as usual. `--json` has a top-level `errors`, the number of declarations with an error (tests included), beside `tests`, and `ok` is the exit status. A namespace that imports one with errors is checked like any other (D3524): what in it only refers to a broken declaration is checked against its statement, and what has to compute with it, or uses one whose statement is broken, waits, said once per broken name per file on its import (``[E-USES-FAILED] `broken` has an error, so 2 declarations here can't be checked until it's fixed``, with a note listing them); its other tests run. A test fails for an open goal only in a project with `check: open-goals: warn` (see [Goals](#goals-)); elsewhere the open goals already fail the run.

When a test fails, `stitchwort test` and the playground's Tests tab say why, as far as they can (D601). If the test is a comparison (`==`, `!=`, `=`, `<`, `<=`, `>`, `>=`), they show the values of its two sides, in the order written; for two lists or two texts that aren't equal, also where they first differ (counting from 0):

```
  ✗ parses the example  ran  (`==` is False)
      left:  [1, 2, 4]
      right: [1, 2, 3]
      first difference at [2]: 4 vs 3
```

A `Bytes` whose bytes are the UTF-8 of a text (no control characters but line ends and tabs) is shown as that text, `"{\"pence\":320}".utf8`, and two of them are compared as texts, so a response's body reads as its JSON; other bytes are shown as `<3 bytes: ff 00 0d>` (the first 16) and compared byte by byte, in hex. A text's symbols (`∧`, `→`) are shown as themselves; only characters that can't be seen (control characters, combining marks alone, spaces other than the plain one) are `\u{…}` escapes. Goals and other messages show such values the same way.

A value whose type has a `Show` written by hand (`instance Token.instShow: Show Token := …`, taking no arguments) is shown by it, in the sides and where they differ, so what the `Show` leaves out (a secret) is not printed; a value of an abstract type is never opened, and is shown by such a `Show` or as `…`. Two such values that are shown alike and differ are reported as `the two are shown alike, and differ in a part that isn't shown (.secret)`, naming the field and nothing in it. Numbers, texts, characters and `Bytes` keep the forms above, and a type whose `Show` takes arguments (`Map`, `Set`, `Fin n`) or is derived keeps its structure.

The comparison can be the last line of a block of `let`s, or an operand of `&&`: the first operand that is false is the one shown, with its text and where it is:

```
  ✗ both parts  ran  (`==` is False)
      left:  3
      right: 4
      in: part1 2 == 4  (day1.sw:14:31)
```

A test that is a `match` (or has one as an operand of `&&`, or under its `let`s) shows the comparison of the arm that ran, when that arm is a comparison written as the arm's whole right side (`| Ok tree => tree.dump == expected`): the values it compared, with the arm's comparison as `in:` (SW-3736). It doesn't in a test that calls `Partial` code, whose sides outside a `match` are shown as any test's are. It works where the arm's sides can be found again in the compiled `match`, which they are for an arm with a plain `==`, `!=`, `>` or `>=`; an arm that is guarded (`| p if c => …`), nested in another `match`, an `if`, or a `<` or `<=` against a literal (`n < 2`, which the checker rewrites to `n <= 1`) says only `evaluated to False`, as does an arm that isn't a comparison. A false operand that isn't a comparison (`isSorted xs`) is named with `in:` alone. The sides are evaluated again only when the test fails (also when the failure comes from the cache, which keeps just the outcome), so a passing test never pays for it, and nothing here changes whether a test passes: the run found `False` first. A value is cut off with `…` after about 200 characters, and one too large to quote is shown as `… (too large to show)`. A test that is none of these (`List.all p xs`, `a || b`, `not (a == b)`, an `if`) reports `evaluated to False`.

Definitions may be named in either case: `length`, or `Not` for a function returning a type.

**Automatic implicits.** An unknown lowercase name in a signature (the whole signature, header parameters included) is bound as an implicit parameter at the front if every use of it is either where a type is expected (`List a`, `a -> b`, `[x: a]`) or the whole argument of a type for a parameter that's a value (Idris's way). So with `type Dial (highest: Nat) = …`, `def part1 (start: Dial highest) (turns: List Turn): Nat` means `def part1 [highest: Nat] (start: Dial highest) …`: its type is the parameter's. "A type" here is a data type, an ability, or a definition whose result is a type (`def Below (n: Nat): Type`). Several are bound in the order of their first uses, and one may depend on another (`(t: Tagged a x)` for `type Tagged (a: Type) (tag: a)` binds `[a: Type] [x: a]`). Uses needing different types are `E-TYPE-MISMATCH` at the later one, with a note. Any other use keeps it an unknown name, so a misspelling doesn't quietly become a parameter: `Dial (highest + 1)` or `… <= highest` in the signature needs `[highest: Nat]` written out. The arguments of an unknown capitalised name count as types, so with `NonEmptyList` not imported, `(xs: List a): NonEmptyList a` binds `a` and reports only the unknown `NonEmptyList`, with its import hint (`examples/reject/autobind-unknown-type-head.sw`). Bound names are in scope by name in the body, as written-out implicits are.

Patterns are variables, `_`, numbers, constructors applied to patterns (nested to any depth, as in `half (Succ (Succ n))`), record patterns ([Records](#records)), or `()`. A number pattern tests for that number, of any size. A negative `Int` number pattern is written `(-k)` in brackets (or as a tuple component, `(-1, 0)`), numerals only; a constructor's argument may be `Some -1`, with a space before the `-` and none after, as `Some (-1)`. A character pattern `'L'` is `MkChar 76 _` (the code as a number pattern, the proof as `_`), so it groups and falls through like numbers, and can be nested in other patterns. A text pattern `"def"` (a text literal without interpolations, text blocks and escapes included) is, on a `Text`, `MkText ['d', 'e', 'f']`, and on a `List Char` the list `['d', 'e', 'f']`: the type of what is matched decides, and a type not known yet is read as `Text`; on any other type it is `E-TYPE-MISMATCH`. Its characters are split like any character patterns, so a match on many texts reads each character once (a trie, with no equality tests), elaborates to the same term as the spelled-out patterns, and gets the same redundancy warnings and arm equations (`kw.eq3: t ≠ "def" → t ≠ "do" → kw t = 0`). Expressions don't change: `"def"` is still a `Text`, so `cs == "def"` on a `List Char` is a type error even though the pattern works. A column of text patterns alone can't cover every text: the error says "no arm matches texts other than "def" and "do"" ("character lists" on a `List Char`), and asks for a last arm with a variable or `_`. A **prefix pattern** `"--" ++ p` matches a text or character list that starts with `--`, the rest matched by `p` (`"a" ++ "b" ++ rest` is `"ab" ++ rest`, and `"a" ++ "b"` is `"ab"`). On a `List Char` it is `['-', '-', ..p]`, `p` any pattern of a `List Char`. On a `Text` it is `MkText ['-', '-', ..r]`, and `p` is a variable, `_`, a text or another prefix (another pattern, such as `[c, ..cs]`, is `E-TEXT-PATTERN`: match on `t.toList` for that); a variable `rest` in `p`'s place is the text of the characters left, bound as `let rest := MkText r` around the arm (and around a guard, which can use it); in a goal there, the text matched is shown as `"--" ++ rest`, and `t = "--" ++ rest` holds by `byComputing`. Recursion on `rest` is structural, `| "ab" ++ rest => 1 + count rest`: a constructor with exactly one field (implicit and proof fields count), and that field data, not a proof, around a strict part of what the same constructor held in the match is smaller than the matched value, so `MkText r` is smaller than the text, and so is `{ steps = rest }` after `{ steps = [_, ..rest] }` on a one-field record; the part must be reached through matched patterns of data, not through a proof, a lambda's parameter or a field read with a dot (`examples/accept/text-patterns-prefix-recursion.sw`, `examples/reject/termination-wrapper-*.sw`). Only the start can be fixed: the left of `++` is a text literal, so `rest ++ ".sw"` and `a ++ "-" ++ b` are `E-TEXT-PATTERN` (test how a text ends in a guard, `| t if t.endsWith ".sw" =>`, or take it apart with `Text.stripSuffix` or `Text.splitOn`), and so is `Some "a" ++ rest`, whose constructor's arguments end before `++` as in an expression: write `Some ("a" ++ rest)`. A prefix covers the texts and longer prefixes that start with it, so one after it is `W-REDUNDANT`; a column of texts and prefixes alone still leaves out other texts ("no arm matches texts other than "--" ++ _ and "-""). An interpolation in a pattern (`"a${x}"`) is `E-TEXT-PATTERN`: a text pattern is one fixed text and a prefix (`examples/accept/text-patterns.sw`, `examples/accept/text-patterns-prefix.sw`, docs/proposals/text-patterns.md). In an arm with a variable or `_` where other arms have numbers, the argument is known to be none of those numbers, and nothing more: not that it's a `Succ` (so with `def make: (n: Nat) -> ResultType n`, where `ResultType` matches `Zero` and `Succ`, the arms `| 0 => …` and `| n => …` check the second arm with `ResultType n` not computing). What it is known not to be is used where another match on the same numbers (or some of them) meets it: that match takes its own catch-all arm (docs/proposals/literal-match-facts.md). So a proof by the same `match` as a program's reaches the program's `_` arm in its own: with `commandOf` matching `'k'`, `'j'` and `_ => None`, a theorem that only `'k'` and `'j'` are commands is `match char with | 'k' => … | 'j' => … | _ => …`, and in the last arm `commandOf char` is `None` (`examples/accept/literal-match-facts.sw`). From hypotheses `n ≠ 3` and `n ≠ 7`, match `n` on `3`, `7` and `_`, rule out the first two with the hypotheses, and the `_` arm knows the rest. This works for `Nat`, `Char` and `Int` patterns (on an `Int`, for the size within each sign), and through `k +` (`f (Succ (Succ n))` takes `f`'s catch-all when `n` is known to be none of `f`'s numbers less 2), but not through other arithmetic, and the facts aren't hypotheses with names. A proof that needs `n ≠ 3` as a value asks `auto` (`byDecision`, or an `[auto]` parameter) for it in the arm: `auto` proves `x ≠ lit` for a number, character or text literal by transporting `x = lit` into a `match` on the literal, which the checker accepts exactly when the arm's mark says `x` is none of the literals above (a literal nested in constructors works too, and a guarded arm above gives no such fact). The goal at the arm lists each fact as a line under the context, `m ≠ 3`, in the arm's own name for the value; an unnamed guard's fact in a proof arm, `_: c == '('` (a `True` fact prints bare after the `_: `), then `_: (c == '(') = False` below (`¬P` below a proposition guard), is a line there too (`examples/goals/guard-facts.sw`; `examples/accept/catch-all-facts.sw`, `examples/goals/catch-all-facts.sw`, docs/proposals/catch-all-facts.md). To use the shape of a number, match on `Zero` and `Succ` instead; a number pattern in a column that also has `Zero` or `Succ` patterns counts down like `Succ`s. On an `Int`, number patterns can be negative, `(-1)`: a match on `Int` numbers splits on the sign (`OfNat` or `NegSucc`) first, so an arm with a variable or `_` knows the sign of the argument in the branch where it is all that matches, but still nothing about its size. On a `Fin n`, a number pattern is `FZero` or `FSucc` around the one below (`2` is `FSucc (FSucc FZero)`), so it mixes with those patterns and a match on `0`, `1` and `2` of a `Fin 3` is complete (leave out `1` and the error names it: "no arm matches 1"); one not below a known n is `E-FIN-LITERAL` ([`Fin` literals](#fin-literals)). The kernel matches a `Fin` one `FSucc` at a time, so a number pattern on one is at most 256 (above, `E-MATCH-SIZE`): compare a larger number in a condition, `| i if i.toNat == 1000 => …` (`examples/accept/fin-pattern-numbers.sw`, `examples/reject/fin-pattern-too-large.sw`). Arms are tried from top to bottom. A name written twice in an arm's patterns matches only when the parts are equal, `| Exactly c, Exactly c => …`: see [A repeated name](#a-repeated-name). Where a pattern can't fail, `let (a, a) := p` and `a a => a` are `E-PATTERN-REPEAT`, since the second would hide the first. A name from outside the arm (a parameter, an enclosing `let` or `match`) isn't counted: the arm's name hides it, with the hint `L-SHADOW` (`examples/reject/pattern-repeat-*.sw`, `examples/accept/pattern-repeat-outer-hidden.sw`, docs/proposals/equality-patterns.md). `()` with a right-hand side matches the unit value; without one, it says the argument's type has no values, and the arm needs no right-hand side. Inside another pattern (`let ((), n) := …`, `| (x, ()) => …`, nested), `()` in an arm with a right-hand side is the unit pattern where what it matches is known to be `()`, and is otherwise absurd; at a type with values that isn't `()` it is `E-NOT-EMPTY`, and `_` ignores the part (`examples/accept/unit-pattern-in-tuple.sw`, `examples/reject/unit-pattern-in-tuple-not-unit.sw`):

```
def absurd: Void -> a
  | ()
```

An equation of two different constructors has no values either, so `()` matches it too: `theorem robotNotBox: Robot = BoxLeft -> Void` is `| ()`, as Lean's `nomatch h` and Agda's absurd pattern. Where the equation is a hypothesis already in scope (a lambda's parameter, or refined by a `match`), `cases` proves any goal from it in one word (see [`cases`](#cases), "Closing a case"). `Robot = Robot` has a value, so `()` there is `E-NOT-EMPTY` (`examples/accept/absurd-distinct-constructors.sw`, `examples/reject/absurd-same-constructor.sw`).

The type is the one the argument has in that arm, after the arm's other patterns and computing: with `beats Rock Rock` computing to `False`, `h: beats Rock theirs` is `False = True` in an arm for `Rock`, so `| Rock, ()` needs no right-hand side. A row's constructor patterns are matched before its `()`, wherever it comes, unless the `()`'s type is empty as it stands (`Void`, an indexed family such as `Fin 0`, or an equation of different constructors), which is refuted at once. On one line, `| Rock, () | Paper, ()` reads `() | Paper` as an or-pattern, and the error says to start the next `|` on a new line. A `match` alternative takes `()` with no `=>` the same way, with one scrutinee or several (D3534, `examples/accept/absurd-match-arms.sw`):

```
theorem rockBeatsOnlyScissors ∀ (theirs: Move) (h: beats Rock theirs): theirs = Scissors :=
  match theirs, h with
    | Rock, ()
    | Paper, ()
    | Scissors, _ => byComputing
```

An arm for such a case can also be left out: see "Impossible cases" under [`match`](#match).

Implicit and auto parameters are in scope by name in every arm, wherever they appear in the signature:

```
def get: (xs: List a) -> (i: Nat) -> [auto ok: i < List.length xs] -> a
  | [], i => Void.absurd (Bool.falseNotTrue ok)    -- ok: i < 0, which computes to False = True
…
```

List patterns: `[]` is `Nil`, and `[p, q, r]` is `Cons p (Cons q (Cons r Nil))`, by identity with the library's `List` (a user's own `Cons` doesn't change it), wherever a pattern is allowed (arms, `match`, `let`, lambdas). Each element is a pattern; a constructor element takes its arguments without brackets (`[Some a, None]`), and `(-k)` works as in tuples. A list pattern may end in a rest: `[x, y, ..rest]` is `Cons x (Cons y rest)`, where `rest` is any pattern (`..rest`, `.._`); `..` must be last and appears once, and `[..p]` is just `p` (`examples/accept/list-rest-patterns.sw`). Patterns take `..` only last (`[..init, last]` is `E-PARSE`: use `List.last` or `List.reverse`). There is no `x :: xs` form, in patterns or expressions. A list pattern is refutable like `Cons`, so in `let` the pattern must still cover the type (`let [a, b] := xs` is `E-LET-REFUTABLE`). A missing case is reported as the constructor that lacks it (see `examples/reject/list-pattern-missing-longer.sw`).

List spreads: in a list expression, `..xs` joins the list `xs` in at that place. `[a, b, ..xs]` is `Cons a (Cons b xs)`, the same as the pattern; `[..xs, y]` is `xs ++ [y]`, `[..xs, ..ys]` is `xs ++ ys`, and `[a, ..xs, b, ..ys]` is `Cons a (xs ++ Cons b ys)`. `..` may come in any position and any number of times; everything after it up to the next `,` or `]` is its list (`[x, ..f y z]`, `[x, ..ys ++ zs]`), and `[..xs]` is `xs`. A final spread is a plain `Cons` chain (no `++ []`), so `byComputing` and equations see through it; a spread elsewhere is a call of `List.append` (the library's, by identity, as list literals use the library's `Cons`), which is stuck on an unknown `xs`. Abilities in the elements and spreads run left to right as written. What is spread may also be any container whose type has a `ToList` instance (the prelude's interface `ToList (c: Type) (item: Type)`, its item type decided by the container; D3960, SW-6037): std gives `Option`, `NonEmptyList`, `Array`, `Vec`, `Set`, `Bag` and `Map` (its `(key, value)` pairs, in key order) one, and not `Text` (write `..t.chars`). `[0, ..opt, 9]`, `[..set]` and `[..rings, inner]` read the container as its items. The spread is checked as a list first; only a type that isn't a list goes through the instance, and at a known type the term is that type's own `toList` applied, the same term and hash as writing `..e.toList`; in generic code (`[auto d: ToList c a]`) it is `ToList.toList` with the dictionary in scope. A type of your own spreads once it declares an instance, `instance T.instToList: ToList T Item := { toList = … }` (`examples/accept/list-spread-to-list.sw`). A tail that is neither is `E-TYPE-MISMATCH`, with a note naming what spreads, that an element is written without `..`, and how to declare an instance; a `Text`, or a container whose items are of another type, gets a note of its own (`examples/reject/list-spread-no-to-list.sw`). The facts of `arithmetic [..]` and `algebra [..]` take no spread. Goals and messages print an open `Cons` chain the same way, `[x, ..xs]`, and a closed one as `[1, 2, 3]`; inside brackets an `append` prints as the spread and items it was built from, so `[0, ..chain, highest + 3]` comes back as written, and at the top of a term `++` stays `++` (`examples/accept/list-spread.sw`, `examples/goals/list-spread-middle.sw`, `docs/proposals/list-spread.md`).

List items: an item of a list literal is an element `e`, a spread `..e`, a guarded item `if c => e` or `if c => ..e`, which is there only when `c` holds (docs/proposals/collection-literals.md §5.4, D3956), or a `for` item, a comprehension's qualifiers and result with no brackets of their own ("List comprehensions" below). `[a, if c => x, b]` is the same term, with the same hash, as `[a, ..(if c then [x] else []), b]`, and `if c => ..xs` is `..(if c then xs else [])` (`examples/accept/list-guarded-item.sw`). A guarded item can come anywhere among the items, any number of times, alone (`[if c => x]`), and beside spreads; `if h: c => x` names the proof of `c` for the item, as a comprehension's guard does. The condition runs where the item stands and the item only if it holds. The condition is read up to the `=>`, as a guard is, so a lambda in it needs brackets. A comma after the item starts the next item, which is always there: in `[if c => x, y]` only `x` depends on `c`; for both, write `if c => ..[x, y]`. There is no `else`: `if c then x else y` is an expression item as before, and `if c then x` with no `else` is `E-PARSE` with a note naming `=>`. A guarded item can't start with `let` (`E-PARSE`, saying to bind the name before the list), its item is an element or a spread (not another guarded item, nor a `for`: `E-PARSE`, with a note giving `[for x in xs, if c => x]` and `if c => ..[for x in xs => x]`), and the facts of `arithmetic [..]` take none. Goals and messages print the spread it stands for. The formatter prints it as written, and a list with one that breaks has one item a line. The self-hosted formatter, `tools/fmt`, refuses a file with one: guarded items are outside its proved slices (D3959).

`NonEmptyList` brackets: where the type a list literal is checked against is a `NonEmptyList a` (`import Std (NonEmptyList)`), the brackets build one, and on a `NonEmptyList` the list patterns match one (D2396, docs/proposals/non-empty-lists.md §7; `examples/accept/non-empty-list-brackets.sw`). The first item that isn't a spread is the `head` and the items after it are the `tail`, a `List` literal: `[1, 2, 3]` is `{ head = 1, tail = [2, 3] }`, `[x, ..xs]` is `{ head = x, tail = xs }`, and spreads before the first item are put in front with `NonEmptyList.prependList` (`[..xs, y]` is `NonEmptyList.prependList xs { head = y, tail = [] }`). The term is that record, the same as writing it in braces. `[]` there is `E-NONEMPTY-EMPTY` ("a `NonEmptyList` can't be empty"), and a literal of spreads only (`[..xs]`) is `E-TYPE-MISMATCH`, since every list spread may be empty, with a note to write `xs.toNonEmpty`, unless one of the spreads is itself a `NonEmptyList` (its type known where the literal is checked): the literal can't be empty then, and `[..xs, ..n, ..ys]` is `NonEmptyList.prependList xs (NonEmptyList.appendList n ys)` around the first such spread (`[..n]` is `n`). A guarded item (`if c => x`) counts as a spread here: `[x, if c => y]` has head `x`, and `[if c => x]` alone is that error, with a note that a guarded item is empty when its condition is false (`examples/reject/non-empty-list-only-guarded.sw`). Any other spread is read as a `List`, a `NonEmptyList` one included, through `ToList` ("List spreads" above): `[..rings, inner]` with `rings: NonEmptyList Ring` is `NonEmptyList.prependList rings.toList { head = inner, tail = [] }`. In a pattern, `[p, ..q]` on a `NonEmptyList` is `{ head = p, tail = q }`, with `q` a list pattern on the tail: `[x]` is `{ head = x, tail = [] }` and `[x, y, ..rest]` is `{ head = x, tail = [y, ..rest] }`, so `[x, ..rest]` alone covers every value, and an arm `[]` is `E-NONEMPTY-EMPTY`. A missing case is named in brackets too (`[_]`), and goals and messages print a `NonEmptyList` as brackets, with its type on the left of `=` or `≠` as for a `Vec` (`([x, ..xs]: NonEmptyList Nat) = …`; "`Vec` brackets" below). Only the expected type decides: with nothing expected, a literal is a `List` (`let xs := [1, 2]` is a `List Nat`; `[3, 1].maximum` is `List.maximum`, an `Option`), and a pattern's type must be known where it is matched, as for record patterns.

`Vec` brackets: where the type a list literal is checked against is a `Vec a n` (`import Std (Vec)`), the brackets build one from its constructors, and on a `Vec` the list patterns match them (D3993, D3994, docs/proposals/vec-literals.md; `examples/accept/vec-brackets.sw`, `examples/accept/vec-brackets-spreads.sw`). `[]` is `VNil`, `[a, b, c]` is `VCons a (VCons b (VCons c VNil))` and `[x, y, ..v]` is `VCons x (VCons y v)`, with `v` a `Vec`: the same term, with the same hash, as the constructors written by hand, checked the same way, so a length such as `n + 2` converts with the literal's `Succ (Succ n)`, and an unknown one is solved (`let v: Vec Nat _ := [1, 2, 3]`). A spread anywhere else is `Vec.append` (std), the rest of the literal its second argument: `[..u, x, ..v]` is `Vec.append u (VCons x v)` and `[..u, ..v, ..w]` is `Vec.append u (Vec.append v w)`, again the hand-written term; a spread's operand that is itself a literal is checked as a `Vec` literal, so spreads nest, `[..u, ..[..v, ..w]]` (`examples/accept/vec-spread-nested.sw`). `Vec.append` recurses on its first vector, so the length is `n + m` with the spreads in order, which computes as far as `+` does: `[..v, x]` has length `n + 1`, which is `Succ n`, and `[..u, x, ..v]` has `Succ (n + m)`, but `[..u, ..v]` is not a `Vec a (m + n)`: that is `E-VEC-LENGTH` ("this list is a `Vec Nat (n + m)`, but a `Vec Nat (m + n)` is expected"), with a note to reorder the spreads or cast with `v.cast (Nat.addComm n m)` (`Vec.cast`, std). Where the expected length is a known number, a literal with another number of items is `E-VEC-LENGTH` ("this list has 3 items, but a `Vec Nat 4` has 4"; with spreads, more items besides them than that). `E-VEC-LITERAL` refuses a guarded item (`if c => x`) and a `for` item (or a whole comprehension), whose number of items depends on a value, with notes giving `Vec.fromList` and `v.map f`; a spread of anything but a `Vec` (a `List`: `Vec.fromList xs` has length `xs.length`). In a pattern on a `Vec`, `[]` is `VNil` and `[p, ..q]` is `VCons p q`, so they refine the length as the constructors do and `[]` with `[x, ..rest]` covers a `Vec a n`; on a `Vec a 2`, `[x, y]` alone does. Missing cases are named in brackets (`[_, _, .._]`), and goals and messages print a `Vec` in brackets with its lengths hidden: `VCons x (VCons y v)` is `[x, y, ..v]`. So that printed goals read back as the same goal, brackets are bare only where the type they are checked against fixes them: the right of `=` or `≠` (which takes its type from the left), an argument to a `Vec` parameter, and a part of a constructor, tuple or list whose own type is fixed. On the left of `=` or `≠` the side carries the equation's type, `([x, y, ..v]: Vec Nat (Succ (Succ n))) = [y, x, ..v]`, also when the brackets are a part of it, `(Some [x, ..v]: Option (Vec Nat (Succ n))) = Some [x, ..v]`; elsewhere, as an argument to a generic parameter, brackets carry their type's name with holes, `(Some ([x, ..v]: Vec _ _)).isSome`; and a `Vec` in brackets is never printed before a dot: `Vec.append [..u, ..v] w`, `NonEmptyList.head [x, ..xs]` (`examples/goals/vec-brackets.sw`). Only the expected type decides, as for `NonEmptyList`: with nothing expected, a literal is a `List`; and a type of your own named `Vec` is not the library's.

Or-patterns: `p | q | …` matches if any alternative does, in arms and `match` alike.

```
def commandOfChar (char: Char): Option Command :=
  match char with
    | 'k' | 'w' => Some (Move North)
    | 'j' | 's' => Some (Move South)
    | _ => None

def warm: Colour -> Bool
  | Red | Yellow => True
  | Green | Blue => False
```

The alternatives are on one line unless it is too long: a `|` that starts a line starts the next arm, so a long or-pattern ends each line with its `|` (the formatter does this). With several patterns, `|` binds tighter than `,`, so `| 0 | 1, Red => …` is `(0 | 1), Red`; brackets put an or-pattern inside another pattern, `Some ('a' | 'b')`, `(0 | 1, x)`, `[_, 'a' | 'b']`. A record field or constructor argument needs parentheses: `{ blocks = ([] | [_, .._]) }`; without them it is `E-PARSE`. An arm with an or-pattern is checked as one arm per alternative, in order, with the same body: so coverage counts each alternative, and a `_` arm after `| 'k' | 'w'` knows the value is neither (`examples/accept/or-patterns.sw`). An effect operation's pattern (`| Parse.stop u, k` in a handler or a `match reify`) can't be an alternative of an or-pattern: each operation keeps a clause of its own (`E-PARSE`). Alternatives may bind names, and every alternative must bind the same ones: `| Some x | None => …` is `E-OR-PATTERN-BINDS` ("`x` is bound in `Some x` but not in `None`"). The body is checked as if written under each alternative, with that alternative's bindings, so a name may have a different type in each, and the body must make sense for all of them; a method call or an overloaded name in it (`x.toText`, `+`) is resolved for each alternative on its own. In a proof, `| Inl same | Inr same => rewrite same` checks with `same: text = "&&"` in one alternative and `same: text = "∧"` in the other. A condition, `| Circle n | Square n if n > 10 =>`, is checked per alternative too. Lean 4 and Rocq check an or-pattern's body the same way; Rust, OCaml and Swift instead require one type for each name. An error in the body names its alternative and the names' types there ("this error is in the alternative `Cheque amount`, where `amount: Text`"), or is reported once if it is the same in every alternative ("in each of the 2 alternatives"); a `?` in the body shows each alternative's goal in one message. In the editor, a name an or-pattern binds is one name: a use goes to the first alternative's binding (go to definition lists every binding), references and rename take all the bindings and uses together, and hover shows the name's type in each alternative when it differs (SW-4250). (D3694; `examples/accept/or-pattern-binding.sw`, `examples/reject/or-pattern-binds.sw`, `examples/reject/or-pattern-error-in-alternative.sw`, `examples/reject/or-pattern-error-every-alternative.sw`, `examples/goals/or-pattern-hole-per-alternative.sw`).

### Declaration order

Declarations can be written in any order: every top-level name (definitions, data types and their constructors, abilities and their operations) is visible throughout its module. So `main` can come first and its helpers below it. The compiler checks each declaration after the ones it refers to, and otherwise in source order; errors are reported, and tests run, in source order. Definitions that refer to each other are checked together, and their termination is decided together (docs/proposals/mutual-recursion.md):

```
def isEven: Nat -> Bool
  | 0      => True
  | Succ n => isOdd n

def isOdd: Nat -> Bool
  | 0      => False
  | Succ n => isEven n
```

- **A type can't mention a definition it's checked together with** (`E-MUTUAL-SIGNATURE`): the definitions in a cycle are finished all at once, and a type may only use what's finished. A proof about `isEven` belongs outside the cycle, where its type computes.
- **A dot call counts as a use of every function it could mean**, before types are known: `x.size` links to every `….size` of the module, unless the declarations make `x`'s type plain. They do for a variable with a written type or bound by a constructor pattern, `(e: T)`, a call of the module's own definition, and a method or field of the module's own type on one of those, each also applied to arguments: in `Cell x rest => (rest ()).map f`, `rest ()` is the field's `Cells`, so the call means `Cells.map` and nothing else, and `c.tail.drop k` means `Cells.drop` when `Cells.tail` returns a `Cells` (`examples/accept/dot-call-receiver-applied.sw`). A declaration's own member written after its name, `rootFrom.unfold`, short or in full, isn't a dot call at all: it means `rootFrom`'s equation and no other `….unfold` (`examples/accept/decreasing-unfold-named.sw`). Where a guess makes a cycle, the error's note names it, and the full name (`Cells.map c f`) or a written type settles it.
- **Inside a cycle, a definition must be given at least one argument** wherever it's used, so the termination checker sees what each call passes: `map isOdd xs` inside `isEven` is refused (`E-TERMINATION`, "used here without all its arguments"), `map (n => isOdd n) xs` isn't. Given some but not all of its arguments, it stands for a function of the rest, `f a b` for `x y => f a b x y`, and every call made through it passes the same `a` and `b`, while nothing is known about `x` and `y`. So it's accepted when an argument that gets smaller is among those given: `applyTo (sumWith n) acc` inside `sumWith`, which recurses on `n` (`examples/accept/partial-recursive-call.sw`). When the argument that gets smaller isn't given, it's `E-TERMINATION`, with a note saying so (`examples/reject/partial-recursive-call.sw`). Lean does the same for structural recursion: a recursive call needs its arguments up to the one it recurses on, and may leave out those after it. Outside the cycle, anything goes. The cycle is the calls the definitions really make once checked: `tree.size`, which before types are known might mean any `size` in the module, doesn't put an unrelated `Box.size` into it, so `boxes.map Box.size` is fine (`examples/accept/termination-dot-guess-bare.sw`).
- **A `match` on a tuple of the parameters hides their parts from the termination checker**: in `match (xs, n) with | (_, Succ m) => f m xs`, `m` is a part of the tuple, not seen as a part of `n`, so the call is `E-TERMINATION`, with a note saying why. Match the parameters themselves, `match xs, n with | _, Succ m => f m xs`, or write clauses on them (`examples/reject/termination-tuple-match.sw`).
- **A lambda applied to a variable is seen through**: `tree |> matches | Node _ kids => forestOk kids` (any clause lambda, or `x |> y => …`, or a written `(y => …) x`) is the lambda applied to `tree`, and where the lambda calls a definition of the cycle, the definition is given to the kernel with that body in place of the application, `tree` in place of `y` (so that is its term: its hash, its equation lemmas and what unfolding it shows), so `kids` is a part of `tree` as in `match tree with` (`examples/accept/clause-lambda-mutual.sw`; a value rebuilt from the pattern, or a bigger one bound by `let`, is still no smaller, `examples/soundness/clause-lambda-rebuilt.sw`, `clause-lambda-let-bigger.sw`, `clause-lambda-under-arm*.sw`). A lambda passed to another function (`kids.all (k => treeOk k)`) is not: its variable stays unknown.
- **Data types that refer to each other are checked together**, like a tree whose children are a forest:

  ```
  type Tree: Type =
    | Node (label: Nat) (kids: Forest)

  type Forest: Type =
    | FNil
    | FCons (first: Tree) (rest: Forest)
  ```

  They must have the same parameters, with the same names, and the same universe (`E-MUTUAL-PARAMETERS`), and their parameters can't mention each other (`E-MUTUAL-SIGNATURE`). Their fields can mention any of the types, but not their constructors (`E-MUTUAL-CONSTRUCTOR`): `(ok: kids = FNil)` in `Tree` is refused. The same goes for what is inside a record of the group, which has no fields until the group is finished: a field's type can't read one (`(full: 0 < length menu.items)` beside `(menu: Menu)`, where `Menu` holds the type being declared), nor build, update or match such a record, and that includes a record that mentions itself and a `new` type's `.value`. State the fact after the types instead, in a type that holds the value beside it: `type FullMenu = { menu: Menu, full: 0 < length menu.items }`. None of them may occur to the left of an arrow in any of their fields (`E-POSITIVITY`), or inside another type except at a parameter that type only stores (see nested types, below). Propositions defined together can only be matched on to produce other proofs (`E-PROP-ELIM`). Functions over them are ordinary definitions that call each other: `size (Node n kids) = Succ (sizeForest kids)` is a smaller call, since `kids` is part of the tree. They get derived `==`, `<` and `${…}` as any type does, made together once the last of them is declared, when every one's fields can be compared (else none of them, with a note naming the field); one whose module writes its own `DecEq` keeps it while the others are derived (its `Ord` instance is derived once its `DecEq` is checked, as a single type's is), but one with its own `Ord` or `Show` stops that interface for the whole group, since the derived ones would disagree with it (`examples/accept/mutual-data-derived.sw`, `examples/reject/derived-through-own-instance.sw`).
- **A data type may contain itself inside an earlier data type** (a nested type), at a parameter that type only stores, as `List` stores its elements:

  ```
  type Packet: Type =
    | Number (value: Nat)
    | Packets (items: List Packet)
  ```

  `List Packet`, `List (List Packet)`, `Option (Packet, Nat)`, `Vec Packet n`, `All (t => Typed t r) bs`, and a member of an earlier group such as `Tree Packet` (with `Tree` and `Forest` defined together) are all allowed. Refused (`E-POSITIVITY`), with the reason named: a type whose parameter is a function's input (`Neg (a) = MkNeg (consume: a → Nat)`), in an index, in another parameter's type (`List.Member a xs`), or inside an equation or a definition; a definition standing for a type (`Children := List`), which isn't looked into; a quotient (`Map`, `Set`; for a `Map`'s values, use `Map.Tree`, the search tree a `Map` is made of, as in `env: Map.Tree Text Value`, `examples/accept/map-tree-environment.sw`, and the message says so); and a field whose type mentions an earlier field that holds the type (`(n: Fnat) (m: Fnat) (same: n = m)`, `(kids: List T) (ok: kids.length = 2)`). Functions over a nested type recurse structurally through a helper for the container, defined together with them: `size (Packets items) = Succ (sizeList items)`, `sizeList (Cons p rest) = size p + sizeList rest`. A proposition with a nested field can only be matched on to produce other proofs (`E-PROP-ELIM`). Derived `==`, `<` and `${…}` are generated for a type nested in any earlier data type without indices (`List`, `Option`, pairs, a type of the program such as `Spaced (a: Type) = { blankBefore: Bool, line: a }`, a member of an earlier group, and those inside each other, `List (List T)`, `Option (T, Nat)`), with a helper for each container defined together with the type's function, as `sizeList` is with `size`: `Packets [Number 1] == Packets [Number 1]`, `Number 9 < Packets []`, `"${Packets [Number 1, Packets []]}"` is `Packets [Number 1, Packets []]`. `<` and `${…}` must agree with the container's own, so they're derived only through `List`, `Option`, pairs and types whose own are derived too: through one whose module wrote its own `Ord` or `Show` (`NonEmptyList`'s), only `==` is. A container's proof field (of any proposition, not mentioning an earlier proof field) is left out, as a type's own is (`examples/accept/nested-data-proof-field.sw`). Through a `Vec` (an index) or a quotient there are none, and the note names the container (`examples/accept/nested-data-derived.sw`, `examples/accept/mutual-data-derived.sw`, `examples/reject/nested-data-derived-vec.sw`, `examples/reject/derived-through-own-instance.sw`).

  **Generated size and induction** (`examples/accept/nested-data-induction.sw`). A nested type `T` in `Type`, not defined together with others, that holds itself (at its own parameters) inside `List`, `Option`, pairs, or another data type that isn't defined together with others and isn't nested itself (`Vec`, a type of the program), at any depth, gets these, unless the module declares the name itself:

  - `T.size`: one more than the sizes of the fields that hold `T`, counting a container's constructors too, so `Packet.size (Packets [Number 1])` is 4 (`Packets`, `Cons`, `Number`, `Nil`).
  - `T.induct`: one case per constructor, named after it in lower case, taking the fields and then a hypothesis for each field that holds `T`: `motive x` for a field `x: T`, the container's `All` of the motive for a field inside one, composed for nesting (`List.All (List.All motive) rows`, `Option.All (Pair.All motive (x => Unit)) next`). For `Packet`: `(motive: Packet → Prop) → ((value: Nat) → motive (Number value)) → ((items: List Packet) → List.All motive items → motive (Packets items)) → (x: Packet) → motive x`. Indices go to the motive: `(motive: (i0: Nat) → Ranked i0 → Prop) → …`.
  - `T.inductMem`, when a field is a `List T` or an `Option T` itself: the same, with that field's hypothesis for every member, `(q: Packet) → List.Mem q items → motive q`, or `(q: T) → next = Some q → motive q` for an option.
  - `D.All` for a container `D` declared in the same module that has no `D.All` of its own: `Bag.All: [a: Type] → (a → Prop) → Bag a → Prop`, a predicate for each parameter that the type only stores and that is a `Type`, true when every value of that parameter in it satisfies it. It can be used above the type that makes it. A container from elsewhere (`Vec`, a library type) gets a hidden one, which `T.induct`'s type shows as `T.%Vec%All`. The library's are `List.All`, `Option.All` and `Pair.All`, with `List.memOfAll` and `Option.memOfAll` to turn them into membership.

  With `decreasing T.size x`, a recursive call on an element of a `List T` field, brought into scope by `attach`, needs no proof: `auto` finds the element's `isIn` (or a hypothesis `List.Mem y xs`) and the lemma generated for that field (`| Packets items => 1 + (items.attach.map (e => Packet.depth e.value) |> .foldLeft 0 Nat.max)`). An `[auto]` argument is proved the same way: `[auto lt: Packet.size q < Packet.size (Packets items)]`, with `h: List.Mem q items` (or `q ∈ items`) in scope. When it can't be, the message shows the goal as it computes, which mentions a helper the compiler generates, shown as `(helper 1 of Packet.size) items` (it can't be written in source), and a note says so. For an element of an `Option T`, `List (List T)` or another container there's no such lemma; write it by hand (`examples/accept/nested-data.sw`). Nothing is generated, without a message, for types defined together, a type inside a member of a group (`Tree Big`), a type in a container that is nested itself, or in a function's result, a parameter that isn't a `Type` (`All (t => Typed t r) bs`), or an index. The details: [the proposal, As built (stage 3)](proposals/nested-data-types.md#as-built-stage-3).

  The rule and why it's sound: [docs/core.md](core.md#nestable-parameters), [the proposal](proposals/nested-data-types.md). Examples: `examples/accept/nested-data.sw`, `nested-data-shapes.sw`, `examples/soundness/nested-*.sw`.
- **A data type can't be in a cycle with a definition, and an ability can't be in a cycle at all** (`E-MUTUAL-KIND`): that would be induction-recursion, or Landin's knot.
- **A name in the module takes priority over a type variable.** In `def length: List a -> Nat`, `a` is a type variable only if nothing in the module (or an import) is called `a`; otherwise it means that declaration, wherever it is, with a warning (`W-MODULE-NAME`) pointing at both. Write `[a: Type] -> List a -> Nat` to make it a type variable regardless.
- **`auto` only uses decision procedures (definitions marked `instance` returning `Decidable …`) that are already checked and written above the use.** One written above that's still waiting for something below to be checked isn't available yet; `E-AUTO-NONE` says which case applies. Passing the procedure explicitly makes it an ordinary dependency, checked first.
- **`auto` limits how deeply decision procedures depend on each other.** A procedure that needs other decisions (`Decidable.orElse` needs one for each side) uses one level of depth for each, and the search stops after eight (`E-AUTO-NONE`). A decision of a smaller part of the same proposition costs only a fraction of a level, so a long chain of them is not limited by the eight: `n ∈ [1, 2, …]` unfolds to `1 = n ∨ 2 = n ∨ …`, and `auto` proves it for a literal list of 100 elements as quickly as for 9, and says `E-AUTO-FALSE` when `n` isn't in it. The chain is bounded at a couple of thousand steps. Examples: `examples/accept/auto-membership-long-list.sw`, `examples/reject/auto-membership-absent.sw`.

## Definitions in detail

The design is in [the proposal](proposals/declaration-syntax.md). Until 18 October 2026 definitions were a signature line followed by equations (`length : List a -> Nat`, then `length Nil = 0` …), with `->` in lambdas and arms and `let x = e`; that syntax is gone. Some older documents still use it. A header with no body (`def f : T`) is allowed only for the prelude's primitives; anywhere else it is `E-MISSING-DEFINITION`.

```
definition ::= "export"? ("def" | "theorem" | "instance") name binder* ":" type body
body       ::= ":=" expr | arm+
arm        ::= "|" pattern ("," pattern)* ("=>" expr)?
binder     ::= "(" name+ ":" type ")" | "[" name+ ":" type "]"
             | "[" "auto" name ":" type "]" | "[" "auto" type "]" | "(" ")"
interface  ::= "interface" Name binder ("=" "{" fields "}")
test       ::= "test" string ":=" expr
```

```
def total (k: Nat) (lines: List Text): Nat := lines.map (joltage k) |> .sum

def length: List a -> Nat          -- arms: one pattern per argument after the colon
  | []        => 0
  | [x, ..xs] => Succ (length xs)

def total (k: Nat): List Text -> Nat    -- named parameters, then arms
  | []        => 0
  | [l, ..ls] => joltage k l + total k ls

def main(): {IO} () := report (solve IO.readAllLines())

test "parse" := parseBank "102" == [1, 0, 2]
export def identityNat (n: Nat): Nat := n

let x := 1 + 2                       -- in a block
(let x := 1 + 2; x * x)              -- an expression
x => x + 1                          -- a lambda
(x: Nat) (y: Nat) => x + y          -- a lambda with typed parameters
[a: Type] (x: a) => x               -- a lambda with an implicit parameter
match xs with
  | [] => 0
  | [x, .._] => x
handle prog() with
  | return x    => [x]
  | choose u, k => List.append (k True) (k False)
```

- `->` is only the function type. `=>` separates a pattern or parameter from what follows (arms, `match`, handlers, lambdas). `=` is only equality; `:=` gives a body or a `let` its value. Using `=` there is `E-DEF-EQUALS`.
- Parameters before the colon have the same name in every arm and can't be matched. Parameters after the colon are matched by the arms. `()` before the colon is an unused unit parameter (it becomes `_`). So a body written as arms needs an argument after the colon to match: `def gather: List Nat -> Nat` then `| [] => 0` and `| [x, ..rest] => x + gather rest`, not the same arms under `def gather (xs: List Nat): Nat`, where the parameter is named and nothing is left after the colon (that is `E-ARITY`, "arms need an argument after the colon to match; use `:=`": write the parameters the arms match after the colon, or give the body after `:=`).
- **A group is shorthand.** `(a b: T)` means exactly `(a: T) (b: T)`, and `[a b: T]` means `[a: T] [b: T]`, wherever a group is written: a header, a function type, `∀`, `∃`, a lambda, a data type's or ability's parameters, a constructor's fields. The type is checked once for each name, in turn, so a `_` in it, or an implicit argument the compiler fills in (`Box` for `def Box [t: Type]: Type := List t`), is worked out separately for each name: `∀ (x y: _) => x + 1 = 2 ∧ y = True` gives `x` the type `Nat` and `y` the type `Bool`, and `∀ (a b: Box) => a = [1] ∧ b = [True]` holds a list of numbers and a list of booleans. Both forms elaborate to the same term and hash (D3679; `examples/accept/group-*.sw`). As in the split form, a later name's copy of the type sees the earlier names of its group: in `∀ (a b: a) => …`, `b`'s type is the parameter `a`, not a definition `a` outside.
- A lambda's parameters are names, patterns, or typed parameters written as a definition's are: `(x: Nat) => …`, `(x y: Nat) => …`, mixed freely (`x (y: Nat) => …`). A typed parameter takes its type from the annotation, which in a checked lambda must agree with the expected parameter type (else `E-TYPE-MISMATCH`, pointing at the annotation), and which lets a lambda with no expected type be inferred: `(p: Person) => p.name` has type `Person -> Text`. A typed parameter can't also be a pattern, but a pattern can be given a type: `((index, shape): (Nat, Shape)) => index + shape.size` is an explicit parameter of the written type, taken apart by the pattern (tuple, record, constructor, list or nested), so the variables it binds have known types for dot notation. The annotation goes inside the brackets after the whole pattern, and a pattern that doesn't fit the type is an error at the pattern (`examples/accept/lambda-pattern-annotations.sw`, `examples/reject/lambda-pattern-annotation-shape.sw`). Examples: `examples/accept/lambda-annotations.sw`. A lambda with no expected type whose body may perform abilities returns a computation in the row its body works out, closed at the abilities it performs, as if written: in a `{Random}` function, `let later := () => roll 4` is `() -> {Random} Nat`, and `n => (log n; roll n)` is `Nat -> {Log, Random} Nat`. Calling it where those abilities aren't allowed is `E-ABILITY` at the call; passing it where a pure function is expected is `E-TYPE-MISMATCH`. One bound by `let` whose body performs nothing (`let pick := (n: Nat) => xs.filter (x => x == n)`, whose callback is pure) is a pure function, and its calls are plain calls wherever they are (`examples/accept/let-lambda-pure-call.sw`). A lambda called where it is written, with an argument for each parameter, runs its body there: in a `{Fail}` function, `(x => double (parse x)) t` performs what `parse` does (SW-5435), and a body of lines performs what they do: `(x => (x; 1)) 2` performs nothing and is a plain `Nat` (SW-5490). Examples: `examples/accept/lambda-inferred-effects.sw`, `examples/reject/lambda-inferred-ability-not-allowed.sw`, `examples/reject/lambda-inferred-effectful-as-pure.sw`.
- A lambda may bind implicit and `auto` parameters, written as a header writes them: `[a: Type] (x: a) => x`, `[a b: Type] => …`, `[auto h: Ord a] => …`, `[auto Ord a] => …` (docs/proposals/lambda-syntax.md §4.3, D91). Each parameter has a mode, explicit, implicit or auto, matching the three kinds of function type. Checked against a function type, a `[a: T]` parameter takes the type's leading implicit parameter (an `[auto h: P]` one its leading auto parameter), binding it by its own name so the body can use it; the written type must agree with the expected one. It never has a parameter introduced in front of it: against anything else (an explicit function type, an auto parameter where an implicit one is written or the reverse, a type that isn't a function) it's `E-TYPE-MISMATCH`, "this lambda takes an implicit parameter first, but the expected type `Nat -> Nat` takes an explicit one". Inferred with no expected type, it has an implicit (or auto) function type: `let pick := [a: Type] (x: a) (y: a) => x` is `[a: Type] -> a -> a -> a`, and each use of `pick` fills in `a`; such a lambda isn't applied to an unknown where it's written, only where it's called. As a definition's whole right-hand side (every arm's), it takes the signature's implicit parameters after the last pattern itself, rather than the signature putting them in scope: `def idf: [a: Type] -> a -> a := [a: Type] => (x: a) => x`. A lambda without `[…]` parameters is unchanged: checked against `[a: Type] -> a -> a`, `x => x` has the implicit parameter introduced for it, under a name it can't use. `[a] => …` (no type) is `E-PARSE`, "a parameter needs a type". Examples: `examples/accept/lambda-implicit-parameters.sw`, `examples/reject/lambda-implicit-mode-mismatch.sw`, `examples/reject/lambda-auto-mode-mismatch.sw`.
- A lambda is a run of parameters followed by `=>`: `x => e`, `x y => e` (curried), `_ => e`. `x => y => e` is the same function as `x y => e`, also where there is no expected type: a `let`-bound `x => y => x + y` is inferred as `x y => x + y` is (SW-910, `examples/accept/lambda-nested-arrows.sw`). A parameter is a lower-case name, `_`, a typed group (`(x: A)`, or `[a: A]`, `[auto h: P]`), or a pattern in brackets (`(a, b)`, `(MkPair a b)`, `{ name, .. }`); `(a, b) => e` is one pair taken apart, not two parameters (for two, write `a b => e`). A constructor or number parameter needs brackets too: `(Trivial) => …`. A lambda is a whole expression only: after `:=`, `=>`, `then`, `else`, `|>`, an opening bracket or a comma, a record field's `=`, or at the start of a block line. As an argument or an operand it needs brackets. There is no backslash form. A lambda takes no result type: `(x: A): B => e` is `E-PARSE`, "a lambda doesn't take a result type"; annotate the body, `(x: A) => (e: B)`, or the `let`, `let f: A → B := x => e` (`examples/reject/lambda-result-type.sw`, `examples/accept/lambda-result-annotation.sw`).

> **Lambdas used as arguments need brackets:** `map (x => x + 1) xs`. Without them, `map x => …` is a two-parameter lambda whose first parameter is named `map`. A lambda with two or more parameters whose first parameter hides a function in scope gets the warning `W-LAMBDA-SHADOW`, and an error inside it gets a note saying to bracket the lambda (an ability's operation counts when its first argument is a function, so a spec's `read value => …` doesn't warn about `Files.read`). Example: `examples/accept/lambda-shadow.sw`, `examples/reject/lambda-forgotten-brackets.sw`.

- A handler clause is `| op x, k => body`: the operation's argument, then the continuation's name. The argument is one atomic pattern, so bracket a tuple or a constructor: `| op (a, b), k => …`, `| op { name, .. }, k => …`, `| op (MkKey code), k => …`, nested as deep as you like. A clause answers every use of its operation, so the pattern must match every value, as a `let`'s must: `| op p, k => body` is `| op x, k => body` with `let p := x` as the body's first line. A pattern that can fail (`0`, `Some x`) is `E-LET-REFUTABLE`: name the argument and use `match` inside the clause. Do the same for an operation whose result type depends on its argument (`pick: (request: (Bool, Nat)) → {Pick} Reply request`) where the clause resumes with a different type in each case: a `match` on the whole argument refines the continuation's type, one on a part the pattern bound doesn't, as after a `let`. A name written twice in a clause that takes its argument apart, the continuation's included, is `E-PATTERN-REPEAT`. The clauses of `match reify` take the same patterns. `return` takes a name or `_`. Examples: `examples/accept/handler-clause-patterns.sw`, `examples/reject/handler-clause-refutable.sw`.

**Layout.** Let *D* be the column of the declaration's `def`, `theorem` or `export`.

1. Comments and blank lines never matter for layout.
2. The header may continue on later lines, each indented more than *D*.
3. A `:=` body is on the header's line, or a block on the next line indented more than *D*.
4. Arms start on their own lines, not on the header's line. Each arm's `|` starts a line, and all of them are at one column *A*, more than *D*. A `|` between *D* and *A* is an error.
5. An arm's body can continue on lines indented more than *A*. A line at column *A* or less ends the arm. So a `match` or `handle` inside an arm must indent its own `|`s more than *A*; a `|` at column *A* is always the definition's next arm.
6. The definition ends at the first line at column *D* or less. Any other token at column *A*, or between *D* and *A*, is an error.
7. Inside `( )`, `[ ]` and `{ }`, layout ends nothing. A `|` in `{State s | e} B` belongs to the row.

### Local definitions

A `def` or `theorem` may stand in a block wherever a `let` may (the body of a definition, an arm, a `match` alternative, a lambda body, a `test`). It has the same form as at top level, arms and all:

```
def sumTo (n: Nat): Nat :=
  let start := 0
  def go: Nat -> Nat -> Nat
    | Zero, acc => acc
    | Succ k, acc => go k (acc + Succ k)
  go n start
```

- **Scope is top-down.** A local definition sees the parameters, pattern variables and earlier `let`s above it, and is visible to the lines below it. A later local definition or `let` of the same name shadows it, as a `let` does.
- **Consecutive local definitions form a group**: each may use the others in the group (and itself), so `isEven` and `isOdd` can be written one after the other.
- **Each is lifted** to a top-level definition `sumTo.go`. It takes as leading parameters the outer variables it uses, and the ones their types mention (a proof `ok: i < 5` is captured together with `i`). A captured implicit or auto parameter stays implicit or auto. A local definition and its owner may call each other, and termination is checked on the lifted program, as for any definitions that call each other.
- **Parameter order.** The captured variables come in the order they are written: the header's parameters (before the colon), then the arm's pattern variables from left to right, then `let`s and earlier local definitions, each moved later only when a type needs a variable that comes after it. So in `| Cons line rest, c, Succ k, d => def left: Nat -> Bool | …` a `left` that uses `rest`, `k` and `d` is `reach.left rest k d`, then its own argument (`reach.left rest k d c`), whatever order the compiler splits the arguments in. Lifted `match`es take their variables in the same order. A call with a wrong argument shows the definition's whole signature (`examples/reject/local-def-wrong-order.sw`). Examples: `examples/accept/local-def-capture-order.sw`.
- **A `let` it uses is computed once per call of the owner** (SW-6607), as a closure's capture would be. For proofs the lifted `sumTo.go` re-creates the `let` inside it, so lemmas about it know the value and its signature doesn't take it; when running, the owner and its helpers (lifted `match`es that call it included) instead call a twin `sumTo.go%run` that takes the value the owner computed after the captures. A call where the `let` isn't in scope (from another declaration, say) runs `sumTo.go`, which computes it again. `examples/accept/local-def-let-once.sw`.
- **Naming from outside:** `sumTo.go`, and `f.go.inner` for a definition inside `go`. Names are unique within one top-level definition (`E-DUPLICATE`), even if a later one shadows an earlier one, because the lifted names are all `f.name`.
- **Local methods** (D4040-D4043, docs/proposals/local-methods.md): a local definition named `T.f`, with `T` a named type (the program's own or the library's, `def List.pairsUp …`), is found by dot notation on a value of type `T` in the lines below it, `shape.fitsHere` and the section `.fitsHere`, before `T`'s own namespace; written in full, `Shape.fitsHere shape`, it means the same. It takes the receiver as its first explicit argument and captures like any local definition. Dot notation finds it only in its block, but, like any local definition, it has an outside name, its owner's followed by its own in full (`total.Shape.score k shape`, captures first then the receiver), which a theorem elsewhere can state (SW-6886; D4043 reopened: AoC 2026 day 10 needed a fact about one). A proof's local methods stay private to it (`E-PROOF-PRIVATE`). A qualifier that isn't a type is `E-LOCAL-DEFINITION`; a name the type already has, its own or from an extension the file sees, is `E-EXTENSION-CLASH` at the local `def`; two of the same name in one definition are `E-DUPLICATE`, as for any local definition (an arm checked in several cases is fine). A local method and a plain local definition of the same short name don't clash. Examples: `examples/accept/local-methods.sw`, `examples/accept/local-method-named-outside.sw`, `examples/reject/local-method-*.sw`.
- **What a proof defines is private to it** (D3736): a local `def` or `theorem` in a theorem's proof (`t.go`, `t.go.inner`, its equations `t.go.eq1`, and `f.lemma.go` in the proof of a local theorem `lemma` of `def f`) can be used only inside that proof. Named anywhere else (another declaration or file, `stitchwort axioms`) it is `E-PROOF-PRIVATE`, whose note says to make it a top-level `theorem` or `def` instead. The proof is sealed, so nothing outside depends on how it was done, and a namespace's interface digest leaves these definitions out (parallel-checking.md §11). A `def` or `instance` isn't sealed, even one whose type is a proposition: its body computes, so its local definitions stay nameable. Examples: `examples/accept/proof-local-defs.sw`, `examples/reject/proof-local-def-named-outside.sw`.
- **Lemmas:** a local `theorem goZero (a: Nat): go 0 a = a := byComputing` about a local function works when that function doesn't call its owner (it must be finished for the lemma's type to compute). If the function calls its owner, it isn't finished while the owner is checked: a proof that needs it to compute fails (with a note suggesting a top-level theorem about `f.go`), and a lemma whose type mentions it is `E-MUTUAL-SIGNATURE`.
- **A `match` in the body works the same** (SW-5107, docs/proposals/body-match-lifting.md): written where a local definition could be (`let f: Nat → Nat := match | …`, a record field `f = match | …`, an argument, inside another `match`), it computes in a `rewrite`, an instance search or a type later in the same body, once it is finished and calls nothing unfinished. When the body first fails, such `match`es are defined with the local definitions, and the body is checked again with them. A `match` that calls its owner doesn't compute there, and an error that shows it as `(match …)` has a note saying so (`examples/accept/proof-through-body-match.sw`, `proof-through-let-match.sw`, `proof-through-nested-match.sw`, `instance-at-body-match-type.sw`; `examples/reject/body-match-calls-owner.sw`, `rewrite-through-body-match-calling-owner.sw`).
- **Limits:** a recursive local definition can't be `{Partial}` (`E-LOCAL-DEFINITION`; define it at top level). A local definition in a cycle with its owner, passed unapplied, is given only what it captures, so it's refused (`E-TERMINATION`) unless that includes something that gets smaller (`examples/accept/partial-recursive-call.sw`). A block must end with an expression (`E-PARSE`).
- There is no `where` clause: after a body or the last arm it is `E-WHERE`, which points to local definitions.

Examples: `examples/accept/local-defs.sw`, `examples/accept/local-defs-effects.sw`, `examples/extract/local-defs.sw`. Design: [syntax-conveniences.md](proposals/syntax-conveniences.md) section 3.

**Exact arity.** Every arm has exactly one pattern for each explicit argument after the colon. These are counted after unfolding definitions, up to the first thing that isn't a function type (such as an ability row). So `def f: Nat -> Nat -> Nat` needs `| Zero, y => y`, not `| Zero => y => y`. Fewer patterns is `E-ARITY`, as is a different number in different arms. A `:=` body has no arity rule. Implicit and auto arguments after the colon aren't matched; they're in scope by name.

**`E-DUPLICATE-PARAMETER`.** The names of the header's parameters, and of the implicit and auto parameters after the colon, must all be different.

## Namespaces and imports

Names are grouped into namespaces (docs/proposals/namespaces.md). The library is `Std`. A program sees its **prelude** without asking (docs/proposals/prelude-slim.md §3): the types built-in syntax needs, `Nat`, `Int`, `Bool`, `Char`, `Text`, `List`, `Pair`, `Unit`, `Void`, `Not`, `And`, `Or`, `Exists`, `Decidable`, plus `Option`, `Result` and `Ordering`; the interfaces `DecEq`, `Ord`, `Add`, `Sub`, `Neg`, `Mul` and `Show`; the ability `IO`; and `not`. A prelude type comes with its own declaration: its constructors (`Cons`, `List.Cons`), its record fields, an ability's operations (`IO.print`, `IO.readLine`, `IO.readAll`) and an interface's methods (`Ord.compare`). **The rest of its namespace needs an import**: `List.map`, `Nat.addComm` and `IO.readAllLines` need `import Std (List, Nat, IO)`, and without it the error says so ("`List.map` needs `import Std (List)`"). `Std.List.map`, written in full, always works. **Dot notation and pipes need no import**: in `xs.map f` and `xs |> .map f` the value's type picks the namespace. Other library types (`Map`, `Set`, `Bag`, `Vec`, `Array`, `Fin`, `Stream`) aren't in the prelude: even the type's name needs `import Std (Map)`. `auto` and instance search see the whole library, whatever is imported.

**`Bytes`** (`import Std (Bytes)`; docs/proposals/http.md §1) is a run of bytes, each a `Byte` (`{ value: Nat, small: value < 256 }`; `Byte.wrap n` is the byte `n % 256`, `Byte.ofNat n` an `Option`). To proofs it is its list, `toList`, with every operation defined on it; when run (native code, `--machine`, the playground) it is a piece of a shared buffer, so `length`, `get`, `take`, `drop`, `slice`, `splitAt` and `uncons` are O(1) and a piece copies nothing (it keeps its buffer alive, except that a piece of at most 32 bytes from a buffer of 1,024 or more is copied). `find from wanted`, `startsWith`, `span passes` and `==` read it; `Bytes.concat pieces` builds one buffer from a list of pieces, each byte copied once, and `Bytes.append a b` joins two (`++` is for texts and lists). `text.utf8` is a text's UTF-8 and `bytes.toText` reads strict UTF-8 back as an `Option` (`Bytes.utf8RoundTrip`: `text.utf8.toText = Some text`); `bytes.toTextLossy` never fails: it gives one U+FFFD for each ill-formed part, a part being as long as it can be while still beginning a well-formed character (a character cut short is one U+FFFD, a byte that begins nothing is one each), which is the Unicode Standard's recommended practice (chapter 3, "U+FFFD Substitution of Maximal Subparts") and what browsers (the WHATWG Encoding Standard) and Rust's `from_utf8_lossy` give; it changes nothing in well-formed bytes (`Bytes.toTextLossyOfToText`: where `bytes.toText = Some text`, `bytes.toTextLossy = text`; and `Bytes.utf8LossyRoundTrip`: `text.utf8.toTextLossy = text`). For a reader of a text protocol (none of these has a native of its own): `endsWith`, `contains`, `split separator` (a list of pieces that share the buffer), `dropWhile`, `dropEndWhile` and `trimBlanks` (spaces and tabs, `Byte.isBlank`), `toAsciiLower` and `equalsIgnoringAsciiCase`, `map`, `foldLeft`, and `toNatDecimal (maxDigits := 19)` and `toNatHex (maxDigits := 8)`, which are `None` unless there are from 1 to `maxDigits` bytes and each is a digit, so a long run of digits from the network is refused before any arithmetic. A loop that steps with `uncons`, `drop` or `find` says `decreasing bytes.length` and cites a length lemma at each call, so it needs no fuel: `Bytes.unconsLength bytes first rest found` (under `match found: bytes.uncons with`), `Bytes.findDropLength` for a cut at a found separator, and `lengthDrop`, `lengthTake`, `lengthSlice`, `lengthAppend`, `lengthSplitAt` and `findFits` for `arithmetic` (std/Bytes/Length.sw; `decimal` in docs/proposals/http/reader-bytes.sw is an example). `Bytes.fromNats`, `toNats`, `fromList` and `toList` convert in O(n). Under `--js` a `Bytes` is its list and the operations run as defined. `Bytes` has no times yet: `f.time` can't be made for a definition that builds a `Bytes` from a list or reads its bytes, nor for one that calls a `Bytes` operation (each does), since the buffer's costs aren't the list definitions' (SW-7722). A `Byte` whose bound relies on an open goal that is false (`{ value = 300, small = ? }`) stops a run that puts it in a `Bytes`, as `E-UNREACHABLE`; the reference evaluator and `--js`, where a `Bytes` is its list, go on with the number. There is no byte literal (`"GET".utf8` is a constant), and a number isn't a `Byte` pattern: test `byte.value`.

**`Array a`** (`import Std (Array)`, D2508; docs/proposals/arrays.md) is a sequence with constant-time `get`, `getOr`, `getLt` (with an `auto` proof that the index is in range), `set`, `push` and `size` when run, for indexed state updated in a loop; to proofs it is its list, `toList`. `xs.toArray` needs no import (dot notation). `set`, `push` and `pop` work in place when nothing else holds the array and copy otherwise; a run that makes many large copies says so at its end. `check` warns at a change that will copy (`W-ARRAY-COPY`, SW-5908, D3950): its array is used again afterwards, a lambda captured it, it is a field of a record still in use, a top-level constant, a parameter of a callback whose caller may keep it, or not the definition's own (a call of the program's own function that changes a parameter, an array field of a record parameter, or the array inside a parameter's constructor (`Some a`), warns at the call that passes a shared array, record or value). A function stored in a record (a record of functions, such as `Graph.Costs`) gets no warning when it changes its parameter: whether that copies depends on how the record is used, which the check can't see. Uses in proofs don't count. Nothing is refused. `array.copy` (to proofs `array.copy = array`, `Array.copyEq`; O(n) when run) is a copy made on purpose: a change of its result is in place and gives no warning (`examples/accept/array-copy-*.sw`; docs/proposals/consume-once.md §4 B). See the guide, chapter 6, "Array".

```
import Std (List)
import Text (split, join)

def words (line: Text): List Text := (split line ' ').toList

def count (xs: List Nat): Nat := List.length xs     -- needs `import Std (List)`

def total (xs: List Nat): Nat := xs.sum              -- needs nothing
```

- **`namespace Day05`** is the first line of a file (only comments may come before it). It puts everything the file declares in the namespace `Day05`: `Day05.main`, `Day05.Range.size`, and the file is checked and run as that namespace (`stitchwort run` runs `Day05.main`). A file has at most one namespace line, and `Std` and the library's namespaces (`List`, `Text`, …) can't be used for it (`E-STD-NAMESPACE`, `E-NAMESPACE-RESERVED`). Without a namespace line, names have no prefix, as before. Design: [multi-file.md](proposals/multi-file.md).
- **A qualified name** is written without spaces: `List.length`, `Std.List.Cons`. Its first component is found like any name, or as a namespace (the file's own, then one imported by name, then a project's root namespace); `Std.…` always means the library. A prelude type used as a qualifier without an import reaches only its own declaration (`List.Cons`, `IO.print`); anything else in a library namespace (`List.map`, `Eq.flipped`, `Map.insert`) needs `import Std (List)`, `import Std (Eq)` and so on, or the full `Std.Eq.flipped`; dot notation (`p.flipped`) needs neither.
- **A type owns a namespace** holding its constructors (`Shape.Square`), and so does an ability, holding its operations (`State.get`). Anything declared with a qualified name goes in that namespace: `Shape.area: Shape -> Nat`. A qualifier that names nothing makes a namespace of the file's own (`Geometry.double`). The library's namespaces can't be added to (`E-STD-NAMESPACE`), however they're written: `List.sum` and `Std.List.sum` are both refused. So a type can't be named `Std` where the compiler generates declarations for it (its `==`, say), since they would be in `Std`: `type Std = | S` is `E-STD-NAMESPACE` at the type. In a project, a namespace may add a function to another project namespace's type (`def Grid.probe` in `P.Spec` for `P`'s `Grid`): it is `P.Spec.Grid.probe`, and `grid.probe` finds it only in `P.Spec` and in files that `import P.Spec (..)` ([projects.md](projects.md#namespaces), [extending-types.md](proposals/extending-types.md)).
- **`import N (a, b)`** goes at the top of the file and makes `a` and `b` from namespace `N` usable without `N.`. Importing a type brings its constructors (or an ability its operations). A constructor may also be named itself: listed beside its type, `import N (Nat, O, S)`, it adds nothing, since the type already brings it; listed alone, `import N (S)`, it imports just that constructor, and neither its type nor the type's other constructors. An unknown namespace or name is `E-IMPORT-UNKNOWN`; importing a name the file also declares is `E-IMPORT-CLASH`.
- **`import P (Grid.probe)`** imports one extension (`def Grid.probe` that project namespace `P` adds to the type `Grid`): `x.probe` and `Grid.probe x` find it in this file, and nothing else of `P` comes in; `import P (Grid.probe as p)` gives it the name `p` (`x.p`, `Grid.p x`). The item is `Type.method` written without spaces. It names an extension of a project namespace; anything else is `E-IMPORT-UNKNOWN`. `import P (..)` brings all of `P`'s extensions.
- **An import item may be a namespace** (docs/proposals/import-aliases.md): `import Std (Eq)`, then `Eq.flipped`; in a project, `import Aoc.Year2024.Day13 (Spec)`, then `Spec.fewestTokens` for `Aoc.Year2024.Day13.Spec.fewestTokens`. The item makes its last name a qualifier for that namespace and brings none of the names in it (that is `import Aoc.Year2024.Day13.Spec (..)`); `Spec` alone names nothing (`E-UNKNOWN-NAME`, with a note). Importing a project namespace counts as using it, so it is checked first. The module's own names come first: an item hidden by a declaration of the module's (`def Spec`) or by a namespace of its own (`def Spec.f`) is `E-IMPORT-CLASH`. An imported namespace never hides anything else silently: if its name also means something else here (another imported `Spec`, a type `Spec` from an import or a `(..)`, a project's root namespace, the prelude's `List`), each use is `E-AMBIGUOUS`, which lists the full names to write. Goals print the short form where it means the same declaration (`Spec.fewestTokens`). There is no `import M as A`: it is `E-PARSE`, with a note giving the item form.
- **`import M (x as y)`** imports `M.x` under the name `y` in this file; that item doesn't bring `x` (`import M (x, x as y)` brings both). It works for every kind of item: a definition or theorem (`import Std.List (length as count)`), a type or ability (`import Shop.Spec (Status as Owing)`: `Owing` is the type and `Owing.f` its namespace, and its constructors keep their own names, `Paid`, `Owing.Paid`), and a namespace (`import Shop (Spec as S)`, then `S.total`). The new name starts with a capital letter exactly when the old one does (`E-PARSE`). The rules are an ordinary import's: a declaration of the file's with the new name is `E-IMPORT-CLASH`; two items with the same new name are `E-AMBIGUOUS` where it's used; writing the old name gets a note giving the new one. Goals and messages write the new name where it means the declaration, so a printed goal pastes back; hover and go to definition on the new name, or on either name in the import, show the declaration itself. Hashes don't depend on the name used. `(..)` takes no `as`. `import N (..)` brings every name declared directly in `N`, below the names imported by name (`import List (..)`, then `map`, `filter`, …); it can't name the file's own namespace, `Std` itself, or a type of a project namespace (`E-IMPORT-WILDCARD`). An import's namespace is found without looking at the other imports, so a library namespace whose name isn't in the prelude is written in full: `import Std.Effect (Comp)`, `import Std.Map (insert)` (while `import List (map)` works, `List` being a prelude name). `import Std (List)` is how a file asks for a prelude type's namespace; it isn't a duplicate of the prelude.
- **In the editor**, an `E-UNKNOWN-NAME` that an import would fix carries it as data (the diagnostic's `data.import`, `{path, item}`), and the language server offers the quick fix "Add `import Std (Map)`": the item is appended to the file's `import` of that namespace if it has one, else a new line goes after the last `import` (or the `namespace` line).
- **In the editor**, an `E-NONEXHAUSTIVE` carries its missing cases as data (`data.missing`, `{arms, more}`: each arm's patterns as in "Missing cases", with `‹name›` where a constructor field has a declared name), and the language server offers the quick fix "Add the missing arms": one `| patterns => ?` line per case after the last arm of the `match` or equations, in the column of the arms, with variables the declaration doesn't already use. When two or more cases are single-column and bind no variables, it also offers "Add the missing arms as one or-pattern": one `| A | B | C => ?` arm of them all (`check --index` lists it among the `fixes` too).
- **Case split in the editor**: a code action with the cursor on a variable between an arm's `|` and `=>` (a function's equation or a `match` arm) whose right-hand side doesn't mention it: "Split `x` into its cases" replaces the arm with one copy per constructor of the variable's type, the variable written as the constructor's pattern (a list as `[]` and `[x, ..xs]`, a pair as `(a, b)`) with fresh variable names. The type comes from the checker's context at the arm's right-hand side; types without data constructors (functions, indexed families) offer nothing.
- **Split from a `?` in the editor**: a code action with the cursor on a `?` (or on a parameter's name in the header of a declaration whose body is a single `?`): "Split on `x`" for each variable in scope whose type is a data type without indices, not a proposition. It replaces the `?` with `match x with` and one arm per constructor (`| Succ n => ?`, `| [x, ..xs] => ?`), its arms indented under the line. If the `?` is the whole right-hand side of an arm of a `match` that doesn't match `x` yet and the arm doesn't bind `x`, `x` becomes a new scrutinee: the arm becomes one arm per constructor and each other arm gets `_` in the new column.
- **A short name** means, in order: a local variable, the file's own declaration (or a constructor or operation of the file's own type or ability), an import by name, a name from an `import N (..)`, or the default. The first that has it decides ("the file's own" includes the declarations in the namespace's other files, which win over `(..)` imports like the file's; `L-IMPORT-SHADOW` warns where a project `(..)` import brings the name too), so a file can define its own `length` or `Option`; hiding `Option` hides its `Some` and `None` too (they're still `Std.Option.Some`). Two different things at the same level are an error only where the name is used (`E-AMBIGUOUS`): write the full name. That holds for constructors too (D3615): a bare constructor name has one meaning in a file, whatever type a `match` or a signature says it builds, so with `type Token = | Str …` and `type Doc = | Str …` in scope the error lists the candidates (`Doc.Str` or `Token.Str`) and each use is written with its type. A type's own constructors are always reachable as `Type.Ctor`. A type and one of its constructors may have the same name (`type Box = | Box (inner: Nat)`): where a type is written (a parameter's or result's type, an argument of a type such as `List Box`) the short name is the type, and in a value it is `E-AMBIGUOUS` (write `Box.Box`). The same where the constructor is another type's: beside `type Circle = { radius: Nat }`, `type Shape = | Circle (circle: Circle)` holds the type, and so does `def area (c: Circle)` (SW-7879; a constructor of a file's own type still hides a library type of its name, so write `Std.Text` beside `| Text (text: Std.Text)`). A definition and a constructor of the namespace's types can't share a short name: that is `E-DUPLICATE`, once, at whichever is declared later (files in project order), and uses of the name are not reported separately. The same holds for two definitions of one name in one namespace across files (D3671, SW-3479, SW-3471, SW-3474). A data type none of whose constructors can be built without a value of the type itself (every constructor has a field whose type is the type, directly, as in `type Co (a: Type) = { head: a, tail: Co a }`) warns at its declaration (`W-NO-VALUES`, SW-4965): it has no values. It is still accepted; recursion under another type (`List (Rose a)`), a function returning the type, and mutual recursion don't warn (`examples/accept/no-values-warning.sw`). A file's own constructor that hides an imported or prelude one (`type Cell = | Wall | None`, hiding `Option`'s `None`) warns at its declaration (`W-CTOR-HIDES`) where the file also writes the hidden one (`Option.None`); a file that redefines a library type's constructors and never reaches for the originals doesn't warn. A later type mismatch on it says which name hid which; the hidden one is written `Option.None`. So does a mismatch on a definition that hides one an import or an `(..)` import would bring (`closerAhead` here means `App.closerAhead`, which hides `Lib.closerAhead`), and so does any error in a declaration that uses such a definition through others of its namespace: a theorem about `twice` that a `def helper` appended below it made false ends with "`twice` uses `helper`: `helper` here means `App.helper`, which hides `Lib.helper`" (`examples/projects/reject/hidden-import-theorem`). The same holds for an own definition that hides a default name: an own `def not` appended below makes a theorem about `isOdd` fail with "`isOdd` uses `not`: `not` here means `not`, which hides the default `Std.Bool.not`" (`examples/reject/hidden-default-theorem.sw`); an own type named like a default one (`type Pair`) gets no such note, since that is common and usually meant. A theorem that the new definition makes true, and a test that fails when run, get no message (docs/proposals/import-shadowing.md). Goals, hover, counterexamples and the missing-arms fix write a constructor with its type when its short name means something else in the file, so what they print checks when pasted back. The habit that follows: keep types that share constructor names (a lexer's tokens, a printer's documents) in separate files, and import both only in code that really uses both.
- **A project** is a folder with a `stitchwort.yaml` (empty is fine; `sources: [src, lib]` lists the folders to read, default `src`; `audit: allowed-axioms:` and `check: open-goals:` are the other keys, see [Auditing theorems](#auditing-theorems-stitchwort-audit) and [Goals](#goals-)). Every `.sw` file under them starts with a `namespace` line, and files with the same namespace are one module: their declarations are all visible to each other, in any order, but each file has its own imports. Namespaces use each other by `import` or by writing the name in full (`Lib.Range.size`, no import needed); a cycle between namespaces is `E-NAMESPACE-CYCLE`. `stitchwort check`, `test` and `run NAME` look for the project from the current folder up (or take `--project DIR`); a file given by path (`stitchwort run hello.sw`) is checked on its own, using only the library.
- **Syntax always means the library's**: `+`, `==`, `++`, `if`, literals and `()` don't depend on what names a file declares.

## Type synonyms and bracket layout

**Type synonyms.** `type Grid = List (List Nat)` is `def Grid: Type := List (List Nat)`: a transparent name, interchangeable with what it stands for, with its own namespace (`def Grid.rolls (g: Grid) …`, then `g.rolls`). Parameters are written as binders, `type Matrix (a: Type) = List (List a)`, and the type can be a tuple, `type Point = (Nat, Nat)`. After `=`, `{` starts a record and `|` a sum type's constructors (each constructor starts with its own `|`, even a single one: `type T = | Foo (x: Nat)`); anything else is the type. `type T = A | B` and `type T = Foo (x: Nat)` look like sums without their `|`, so they're `E-PARSE` with a note saying so (`examples/accept/type-synonyms.sw`, `examples/reject/type-synonym-*.sw`). An ability row can't be given a name with `type` yet: `type World = {IO, Fail}` is `E-PARSE`, because after `=` the braces start a record type, and the error says to write the row where it's used instead, such as `() -> {IO, Fail} Nat` (`examples/reject/type-alias-ability-row.sw`). A synonym can't be recursive: `type A = B` with `type B = A` leaves neither with a type to stand for (`E-SYNONYM-CYCLE`, `examples/reject/synonym-*.sw`).

**Brackets continue lines.** Inside `[ ]`, `( )` and `{ }`, a line starting with `,` or a closing bracket continues the bracket however far left it starts, so a list can be laid out with leading commas (`examples/accept/list-literal-layout.sw`). A trailing comma is allowed in list, tuple and record expressions and patterns, and in a record declaration's fields. Even in column 0, such a `,` or closer continues the bracket rather than starting a declaration; a declaration keyword (`def`, `type`, …) in column 0 still starts one, so a missing closer is reported where it should be. The house style for a bracket that spans lines is a comma at the end of each line, no trailing comma after the last item, and the closer on its own line in column 0:

```
type Person = {
  name: Text,
  age: Nat
}
```

## Indexed data types

docs/proposals/indexed-families.md §7; `examples/accept/indexed-families.sw`.

- **Indices go after the header's colon**, parameters before it: `type Vec (a: Type): Nat -> Type =`. They can be named, `(len: Nat) -> Type`, and a later one's type can mention an earlier one, `(n: Nat) -> Fin n -> Type`. An index's type must fit in the type's universe, as a field's must, so a type indexed by types is written `Ty: Type -> Type 1` (`E-UNIVERSE` otherwise). Records and synonyms have no indices (`E-RECORD-INDICES`, `E-PARSE`).
- **Each constructor states its result type** after `:`, the type applied to its parameters exactly as declared, then indices: `| VCons (x: a) (xs: Vec a n): Vec a (Succ n)`. `Vec Nat 0` in `Vec (a: Type)` is `E-TYPE-MISMATCH`. Without indices the result type is optional.
- **Implicit fields.** `[n: Nat]` among a constructor's fields is an implicit field. In a constructor of a type with indices, an undeclared lowercase name (`n` above) becomes an automatic implicit field, as in a signature; a use in an index counts (`FZero: Fin (Succ n)` binds `n: Nat`). Automatic fields go first, ordered by their dependencies; one whose type would mention a written field must be written out, after it (`E-IMPLICIT-FIELD`). Implicit fields are filled in by unification when building a value, or named: `VCons [n := k] x xs`.
- **`n + 1` and `Succ n` are the same index**: `+` computes on either side that is a number or a `Succ` (docs/core.md, "Numbers"), so `Vec a (n + 1)` is `Vec a (Succ n)`. A sum of two unknowns, `Vec a (n + m)`, doesn't compute: matching on it is stuck until `n` or `m` is matched (`E-INDEX-STUCK`).
- **In a signature**, a name used in an index is bound automatically even where it's also used as a value: `def head: Vec a (Succ n) -> a`, `theorem leToLeq: Le m n -> m <= n`.
- **Matching** needs no new syntax. Implicit fields are skipped in patterns, or matched by name, `VCons [n := k] _ _` (positional `[k]` isn't allowed). An arm may be left out only when its constructor can't be there (`head` has no `VNil` arm), or when another argument then has no possible constructor (`get: Vec a n -> Fin n -> a` has no `VNil` arm: there, `i: Fin 0`). A left-out arm that can be there is `E-NONEXHAUSTIVE`. It lists every such constructor, as arms to paste (see "Missing cases" under `match`). When the compiler can't tell (an index like `n + m` with `n` unknown, or a type to take apart), it's `E-INDEX-STUCK`: match on `n` first, or use a variable index. `()` works for a family with no possible constructor (`Even 1`). An arm that can never match is the warning `W-UNREACHABLE`, and isn't checked.
- **Running and exporting.** A family's values run like any data type's; its forced fields are stored, and its proof fields are erased. An `export` can't have a family anywhere in its inputs or result, directly, through a synonym, in a container or in a record field (`E-EXPORT`); a function may use one inside (`examples/extract/vec-inside.sw`).

## Records

A record declaration makes a new type with named fields (docs/proposals/records.md, stage 1). Two record types with the same fields are different types. An alias is a type synonym instead (above).

```
type Person = { name: Text, age: Nat }

-- Parameters, universes and dependent fields as for data types: a field's
-- type may mention earlier fields. Proof fields are erased.
type Sized (a: Type) =
  { items: List a
  , size: Nat
  , ok: List.length items = size
  }

def alice: Person := { name = "Alice", age = 30 }       -- every field once, in any order

def newborn (name: Text): Person := { age = 0, name }           -- `name` alone is `name = name`

def birthday (p: Person): Person := { p | age = p.age + 1 }       -- update: a new record

def describe: Person -> Text
  | { name, age } => name ++ " is " ++ Nat.toText age

def nameOf: Person -> Text
  | { name, .. } => name                 -- `..` ignores the other fields
```

- **A literal's type** is the expected one where there is one: a signature, an argument's type, or an annotation, `({ x = 0, y = 0 }: Point)`. Where its type isn't known yet where it's written (a `let` with no type, an argument whose parameter type is still to be inferred, as in `Some ({ … })` or `ns.foldLeft { enabled = True, total = 0 } step`), the literal **waits**, and is checked once something later in the declaration says its type: a later argument (`step: Tally -> Nat -> Tally` makes the accumulator a `Tally`), the other side of a comparison (`==`, `!=`, `=`, `<` and the rest; in `f 1 == Some ({ value = v })`, `f 1` says the type), the other operand of `++`, a `calc`'s goal, or how a `let` is used (docs/proposals/postponement.md, stage 2; `examples/accept/postpone-record-literal-argument.sw`, `examples/accept/postpone-effectful-record.sw`). **Only where nothing in the declaration says it** is the type the one record type in scope by its short name whose fields are exactly the literal's, in any order, with its parameters inferred from the fields (`let p := { row = 1, column = 2 }`, used only as a `Position`'s fields are): the field-name rule, applied at the end of the declaration. None, or more than one, is `E-CANNOT-INFER`, naming the candidates (`examples/accept/record-literal-inferred.sw`, `examples/reject/record-literal-without-type.sw`). An update `{ r | f = e }` whose base has a type not known yet waits for it in the same way, with no default: inside a lambda, `let book := State.get ()` then `State.put { book | pages = … }` checks, the state's type being known once the lambda's row has been compared with the function's; one whose type nothing ever says is `E-CANNOT-INFER`, and a waiting update keeps its base's type parameters (`examples/accept/update-waits-for-type.sw`, `examples/reject/update-type-never-known.sw`). The rule looks only at the literal's field names and the names in scope, never at types inferred elsewhere, so which type it picks doesn't depend on the order things are checked in (docs/proposals/records.md U6, "As built"). A number literal whose type isn't known yet waits too (postponement.md, stage 4), so in `[{ row = 1, column = 2 }].map (p => p.row) == [1]` with `row: Int`, `[1]` is a `List Int` once the rule makes `p` a `Position`. Something that needed the type before the end (a `match` on what is found in one of its fields, with a tuple pattern) can't wait for the rule: an implicit argument it left unsolved is `E-UNSOLVED` at the literal, naming the type the rule chose and saying to give it there or on the `let` (SW-946, `examples/reject/record-literal-type-late.sw`).
- **A proof field may be left out** of a literal `{ … }` or a named construction `C { … }`, and it is found as an `[auto]` argument's proof is: a fact in scope (an `if`'s, a `match` equation, hidden ones included, as below `let Some first := xs.head else …`, the fact an effectful `let` gives, a hypothesis), a check that can be run, or one of the short steps from the facts that [`auto`](#auto-the-term) lists (docs/proposals/effectful-let-facts.md §4(c1), D4091). A proof field is one whose declared type is a proposition, so a data field `x: a` is never looked for, whatever `a` is. With `type Space = { width: Nat, height: Nat, widthPositive: width ≠ 0, heightPositive: height ≠ 0 }`, `{ width = 101, height = 103 }` checks both proofs by running them, and after `Fail.ensure (width != 0 && height != 0) usage` the literal `{ width, height }` reads them from `ensure`'s fact; `if 2 ≤ letters.length then { letters } else …` fills `long: 2 ≤ letters.length` from the `if`'s. A plain `if` on a `Bool` test works too, `if side % 2 == 1 then { side } else …` for `odd: side % 2 = 1`: where a branch's `auto` (a left-out proof field, an `[auto]` argument or the `auto` term) finds nothing, or an `arithmetic` in it can't prove its goal (`if n == 0 then None else Some { n, ok = arithmetic }` for `ok: 0 < n`; `examples/accept/bool-if-arithmetic.sw`), that `if` is checked again as `match _: test with | True => … | False => …`, so the branches have `test = True` and `test = False`, which `auto` reads as the test's proposition (`a == b` as `a = b`, `a != b` as `a ≠ b`, a test with an `@[reading]` as what it reads as: [Readings](#readings-reading-and-read)). That is kept only if it then checks and every `auto` in it finds its proof; otherwise the plain `if` stands, with its error. An `if` that checks without the fact doesn't change, and an `if` inside one being checked plainly leaves the retry to the outer one, so a failing chain of `else if`s costs a few checks per level (`examples/accept/bool-if-reads-equation.sw`, `examples/reject/bool-if-reads-wrong-fact.sw`). Not found is `E-RECORD-FIELD` ("this `Headed` is missing `isHead`") with the goal it looked for and the note "give it (`isHead = …`), or establish it above this line"; a proof decided false is `E-AUTO-FALSE` naming the field ("`0 ≠ 0` is false, so `widthPositive` can't be filled"). A data field left out is today's error, naming every field missing. It doesn't search the library for lemmas: a proof that needs one is given. The field holds the proof found (the fact's variable, or `d.sound rfl` for a check), as if written; a literal that gives every field is unchanged. An interface's law left out of an instance's literal is looked for the same way. A constructor called with every argument named looks too (`Square (side := 1)` for `Square (side: Nat) (positive: side ≠ 0)` is `Square { side = 1 }`); a positional call, or one mixing positional and named arguments, doesn't (`Square 1` is still a function of the proof), since a middle positional argument can't be left out. A goal that still has an unknown in it when the field is left out is looked for later, and its failure names the field too: `E-AUTO-FALSE` says "so `above` can't be filled", and `E-AUTO-STUCK` has a note that it is for that field. An untyped literal that leaves a proof field out, `{ letters }` with nothing giving its type, is still `E-CANNOT-INFER` (field names alone pick a type only when they are all of its fields); when one record type has exactly those fields plus proof fields, a note names it and says to annotate the literal (`({ letters }: Seed)`). (`examples/accept/record-proof-field-found.sw`, `examples/accept/ctor-named-call-proof-field.sw`, `examples/reject/record-proof-field-*.sw`, `examples/reject/record-literal-proof-field-untyped.sw`, `examples/reject/ctor-named-call-proof-field-false.sw`.)
- **`e.name`** reads a field, or calls a function by dot notation: it looks `name` up in the namespace of `e`'s type `T`, finding the field or `T.name`, and passes `e` as `T.name`'s **first explicit argument** (`line.split ','` is `Text.split line ','`; `t.split` alone is `Text.split t`, plain partial application). Nothing is searched: if `T.name`'s first explicit parameter isn't a `T`, the call is `E-DOT-NO-RECEIVER` ("`Nat.firstFrom` doesn't take a `Nat` first, so `n.firstFrom` can't put `n` there"), with a note to call it in full. So a function meant for dot notation takes its main value first (see the [library convention](#pipe-forward-)). The definition of a function in `T`'s namespace that takes a `T`, but not first, gets the warning `L-RECEIVER-FIRST` (in a library file it is an error); `@[noReceiver]` before the `def` opts a helper out, for a function not meant to be called with `.` or `|>`. Implicit and `auto` parameters before the first explicit one are inserted as usual. A nickname's namespace is tried before what it stands for (`p: Price` tries `Price.show`, then `Nat.show`), also when the receiver is a call whose declared result type is the nickname (`(mk n).double` with `mk: Nat -> Meters` tries `Meters.double` first), and also when the receiver's type was inferred from one (with `codes: List Code`, `codes.map (code => code.numericPart)` finds `Code.numericPart`); where the value's type doesn't mention a nickname but is one, and its own namespaces have no `name`, the functions of the nicknames the file sees (its own namespace's, and those its imports bring) are tried next, keeping those whose nickname the value's type unifies with (D3941): with `type Barcode = List Stripe`, `barcodes.concat.width` on `barcodes: List Barcode` calls `Barcode.width`, exactly the term `Barcode.width barcodes.concat` is, and so do `(b ++ b).width`, `stripes |> .width` and `bcs.map .width`; a nickname with parameters fits too (`rows.cells` on `rows: List (List Nat)` with `type Grid (a: Type) = List (List a)`). One of the file's own namespace beats imported ones; two that fit are `E-AMBIGUOUS`, listing them, and an element type not known yet (`[].width`) makes the call wait rather than choose (`examples/accept/dot-alias-fallback.sw`, `examples/projects/accept/alias-dot-fallback-import`, `examples/projects/reject/alias-dot-fallback-ambiguous`). A value whose type no visible nickname fits (`digits: List Int` against `Code = List Nat`) looks in `List` only, and the error's note says so. `p.flipped` on an equation finds `Eq.flipped`, and a dot call on a function (any function type: dependent, or performing abilities) looks in `Function` (D3859): `distanceTo.uncurry` is `Function.uncurry distanceTo`, `pairs.map .uncurry` turns two-argument functions into functions of a pair, and `g.compose f` is `g ∘ f`, `g` after `f`. A record field holding a function is still the record's field (`ops.step 3`); a name `Function` lacks on a proof for every `n` is `E-UNKNOWN-FIELD` with a note to apply it first, `(h n).flipped` (`examples/accept/function-dot-calls.sw`, `examples/reject/dot-on-function.sw`). A constructor written on its own is a value of its type, so `BirthYear.valid "2002"` is `Key.valid BirthYear "2002"` and `Red.backFromRed` is `Color.backFromRed Red`, where nothing else is called `BirthYear`: a namespace, type, definition or local of that name is read first, so a type named like its constructor keeps its namespace, and only where the type has the member, so `False.elim` stays an unknown name whose note says what to write (`h.impossible`). A constructor with fields is a function, so `Box.area` looks in `Function` and its note says to apply it first (`examples/accept/constructor-dot-call.sw`). It's written without spaces around the `.`, binds tighter than application (`f p.name` is `f (p.name)`), and chains (`t.lead.name`, `(f x).age`). Right after a single `.` a keyword is an ordinary name, so a function named by one is called with a dot: `iso.then other` is `Iso.then iso other`, and `o.exists p` calls `Option.exists`; after `..` a keyword stays one, so the spread `[..if c then xs else ys]` reads as before (`examples/accept/keyword-member-names.sw`, SW-6271). `e.f a` is elaborated as the prefix call `T.f e a` is: where nothing needs to run first, the call's result is compared with the expected type before `e` is checked in its parameter's place, so `def c: List Int := [1, 2].map (x => x)` checks, as `List.map [1, 2] (x => x)` does, and a literal receiver takes its type from the call. Dot notation needs `e`'s type only for the head that names the namespace (`List` for a list literal, whatever its elements), found by inferring `e` once and undoing that; the exceptions, which keep the dot reading (receiver first, its type fixed before the arguments are checked), are a receiver that can't be inferred on its own (`[1, 2].map (x => x).map f`: its lambda needs the expected type), a named argument, a call that performs operations (the receiver runs first, then the arguments as written), and `x |> .f`. Where `e`'s type isn't known yet, `e.name` **waits** until something later in the declaration says it, and is then elaborated as it would have been with the type known at once (docs/proposals/postponement.md, stage 2): `let value := ((index, item)) => item.value` followed by `List.sumBy pairs value` works, since the `let`'s use says what `item` is (`examples/accept/postpone-let-lambda-field.sw`), and so does a chain on it, `f => ((f.x 1).x 2).x 3`. The same holds where the result is used: with `let big := e => e.snd > 1`, `big x` where a `Bool` is expected is decided as `x.snd > 1` written out is (`2 <= x.snd`), so a proof about it meets the statement's terms, and anything that uses `big` sees the `.snd` settled once that use has said what `e` is, as if the lambda were written there: a `rewrite` rule (`rewrite List.lengthFilter xs (e => big e)`), a fact given to `arithmetic` (`arithmetic [sq (get x)]` with `let get := e => e.snd`), a `calc` step, a type written with it (`let asProp: small x := less`) (`examples/accept/let-lambda-waiting-decided.sw`, `let-lambda-waiting-rewrite.sw`, `-fact.sw`, `-calc.sw`, `-type.sw`). A wait ends at the end of the application it was written in, or of the declaration; only if nothing in the declaration says the type is it `E-CANNOT-INFER` ("can't tell what `p` is, so can't look up `.name`"), and if the type turns out not to have `name`, the error is the one for that type, at `name`. What is decided from `e.name`'s type in the meantime is decided as for any value of unknown type: a number literal beside it (`p.x + 1`) waits too (stage 4). `people.map (p => p.name)` works without waiting, since `people` is checked first; so does `List.map people (p => p.name)`, which checks `people` first. In an application, a lambda written before the argument that gives its parameter type, and that can't be checked without it, is checked after the later arguments, also when a later argument's type mentions it (that argument may say what the lambda is); the library puts function arguments last, so this rarely matters. Only the checking order changes, not the order arguments are passed or run in). `name()` with no space is a call (see the call style above), and the dot applies to its result: `IO.readAll().lines` is `(IO.readAll()).lines`, and `f().g y` is `(f()).g y`. `f p .name`, with a space, is a method section instead ([Method sections](#method-sections)). See docs/proposals/namespaces.md §4.8.
- **An update** `{ e | f = …, … }` replaces some fields. A later field whose type mentions a replaced one must be replaced too (`E-RECORD-UPDATE`): `{ s | items = xs }` isn't allowed for `s: Sized a`, `{ s | items = xs, size = n, ok = proof }` is. An update may also change the record's type parameters, as Haskell's does: a parameter can change only if every field whose type mentions it is replaced. With `type Timed (a: Type) = { start: a, end: a, label: Text }`, `{ t | start = Int.toNat t.start, end = Int.toNat t.end }` turns a `Timed Int` into a `Timed Nat`, while replacing `start` alone is `E-RECORD-UPDATE`, naming the kept field `end` that fixes `a`. Where the update's type is inferred (a `let`), the update is first checked as written, so `{ t | start = 5 }` stays a `Timed Int`; only if that fails does a parameter only the new fields mention become a new unknown. A parameter that no replaced field mentions never changes (`examples/accept/record-update-type-change.sw`).
- **Record patterns** `{ f = p, g, .. }` work wherever patterns do, nested in constructors and other records, when the type of what they match is known (a parameter's from the signature, or a field's from the constructor around it). After `=`, a constructor pattern takes its arguments without parentheses: `{ items = Cons x xs, .. }`. As a constructor's argument a record pattern is written in brackets, `Cons ({ name, .. }) rest`, or, for a constructor declared with brackets, directly after it, `Some { name, .. }` (next).
- **Braces after a constructor: the declaration decides.** A constructor is declared in one of two styles, and its style says what braces after it mean, in expressions and patterns alike (docs/proposals/brace-syntax-review.md §5; D2481–D2485). It is never decided by field names or types, so no edit to a type's fields changes what working code means; only switching a declaration between the styles does.
  - **Declared with its fields in braces**, `| Meeting { title: Text, minutes: Nat := 30, room: Text }` (defaults after `:=`; implicit fields stay in square brackets before the braces, `| VCons [n: Nat] { x: a, xs: Vec a n }: Vec a (Succ n)`), the braces after `Meeting` name its fields (the next two bullets). Its explicit fields are all in braces or all in brackets: `| C (a: Nat) { b: Nat }` is `E-PARSE`. It can still be applied positionally, `Meeting "a" 30 "r"`, and with named arguments, `Meeting (title := "a") (room := "r")`.
  - **Declared with brackets**, `| Some (value: a)`, `| Cons (head: a) (tail: List a)`, `| Filling`, the braces after it are an ordinary record argument, as after a function: `Some { name = "tea", price = 3 }`, `Some { item | price = 4 }`, `Tagged { name = "tea", price = 3 } "hot"` (more arguments may follow), `readPackets Filling { unread = … }` (the next argument of `readPackets`), and the pattern `| Some { name, .. } => name`. They are `C ({ … })` without the brackets, which still works. Braces that name the constructor's fields (`Circle { id = "a", radius = 1 }` for a bracket-declared `Circle`) fail as a record literal does where a non-record is expected: `E-NOT-A-RECORD` when the first field's type is a known data type ("braces after `Circle` are its first argument, a `Text`, not its fields"), otherwise a type error at the call, `E-CANNOT-INFER` or `E-TYPE-MISMATCH`, with a note to write `Circle (id := …) (radius := …)` or to declare it with braces. A pattern's braces take no further arguments: `Cons ({ name, .. }) rest`.
  - **In argument position** a brace-declared constructor's braces stay an error, a literal or an update (`f Circle { … }` and `f Circle { c | … }` are `E-PARSE`: write `f (Circle { … })`; braces after `Circle` never update a value, so the update's note says `f ({ c | … })`), also in a pipe (`x |> f Circle { … }`), and so does `Circle { … } x` (`E-PARSE`), while a bracket-declared one passes them on to the function or the constructor.
  - A function or type whose name is uppercase keeps its braces as a record argument (`AtR { q = …, n = 0 }`); a record type's own name isn't a constructor (`Item { … }` is `E-NOT-A-CONSTRUCTOR`; a record literal is written without its name).
  - `show` (and the derived `Show`) prints a brace-declared constructor by field name, `Meeting { title = "Standup", minutes = 30, room = "Blue" }`, and a record argument of a bracket-declared one without brackets, `Some { name = "tea", price = 3 }`, so its output is valid source. (A brace-declared constructor with implicit fields is printed positionally.)
- **Named-field constructor patterns** `C { f = p, g, .. }` on a constructor declared with braces match a `C`, naming its fields as a record pattern names a record's: `| Circle { id, .. } => id`, `| Circle { text = t, start = 0, .. } => t`, `| Dot { ref, id, start } => …`, `| Polygon { .. } => …` (docs/proposals/variant-fields.md §4). A field alone binds a variable of its name; fields come in any order, each once; without `..` every explicit field is named (`E-RECORD-FIELD`); a name `C` doesn't have is `E-UNKNOWN-FIELD`, listing its fields. It's the positional pattern with `_` for the fields left out, so it works wherever a pattern does (arms, `match`, `let`, bracketed lambda parameters, nested in other patterns) and coverage is the positional pattern's. Braces take no further arguments (`C { … } p` is `E-PARSE`); a record as the constructor's argument is `W ({ name, .. })`, or by field, `W { person = { name, .. }, .. }`. Implicit fields aren't named in braces (match them positionally, `VCons [n := k] _ _`). When a one-field constructor's field holds a record that has the field names given too (`Wrap { value = n, .. }` where `Wrap`'s one field holds an `Item` that has a `value`), the pattern still names the constructor's field, with the warning `W-RECORD-ARGUMENT`. In expressions, braces after a constructor declared with braces name its fields too (next bullet). Examples: `examples/accept/ctor-field-patterns.sw`, `examples/accept/ctor-braces-record-argument.sw`, `examples/reject/ctor-fields-*.sw`, `examples/reject/ctor-braces-*.sw`.
- **Named construction** `C { f = e, g }` builds a `C` declared with braces by its fields, wherever an expression goes (`Circle { ref = 1, id = "a", text = "t" }`, `Dot { id, ref = 2 }`; docs/proposals/variant-fields.md §4.5). Fields come in any order, a bare `f` is `f = f`, and every explicit field without a default is given once: an unknown name is `E-UNKNOWN-FIELD` (listing the constructor's fields), a missing one `E-RECORD-FIELD` ("this `Circle` is missing `text`"), one given twice `E-RECORD-FIELD`. It is the positional application with the explicit fields in declaration order (`Circle 1 "a" "t"`), so the term is the same. Implicit fields are filled by unification as in a positional application (`VCons { x = 1, xs = VNil }`); naming one is `E-UNKNOWN-FIELD` with a note to write `VCons [n := e] …`. A proof field is an explicit field: it is given (`MkPos { n = 3, ok = arithmetic }`), or left out and found from the facts, as in a record literal (`MkPos { n = 3 }`; "A proof field may be left out", above). When the constructor's one field holds a record, `Tea { name = "tea", price = 3 }` is `E-UNKNOWN-FIELD` with a note to bracket the record, `Tea ({ … })`, or to name the field, `Tea { item = { … } }`. In a computation the field expressions run in the order written, as for record literals. Examples: `examples/accept/ctor-field-construction.sw`, `examples/reject/ctor-construction-*.sw`.
- **Shared fields**: a field name `f` is shared by a data type `T` when every constructor has an explicit field `f` of the same type, a type that mentions only `T`'s parameters and other shared fields (syntactically, on the declared type; an implicit field never counts). `T.f : [params] [indices] -> T … -> F` is then generated (one `case`, a branch per constructor) in `T`'s namespace, so `a.f`, `.f` sections (`xs.map .id`), pipes (`a |> .id`), `T.f a` written in full and proofs (`(Circle 1 "a").id = "a" := byComputing`, or by cases) all work. It applies to every non-record data type, one-constructor ones and indexed families included (`Pair.fst`, `And.left`, `Char.code`). A written `def T.f` when `f` is shared is `E-DUPLICATE` (the note says to delete it and use the field); when `f` isn't shared it's allowed, and dot notation finds it. When `f` isn't shared, `a.f` is `E-UNKNOWN-FIELD` ("`Shape` has no shared field `text`") with a note saying why: only some constructors have it (match on `a` to read it, `| Circle { text, .. } => …`), its type differs (`id` is `Text` in `Dot` but `Nat` in `Polygon`), its type mentions a field only some constructors have, two fields' order is cyclic across constructors, it's implicit, or (in a proposition) its type mentions data that can't be taken out of a proof. `xs.tail` on a `List` is this error (`tail` is `Cons`'s field), with a second note: "for the list without its first item, write `.drop 1`, which is `[]` for an empty list" (`examples/reject/list-tail-drop.sw`). Examples: `examples/accept/shared-fields.sw`, `examples/reject/shared-field-*.sw`; docs/proposals/variant-fields.md §5.
- **Shared-field update**: `{ c | id = x }` on a value of a non-record data type (any number of constructors) rebuilds whichever constructor `c` is, with the named fields replaced. Every named field must be shared; several may be given, in any written order. New values are checked in the shared fields' dependency order; in a computation the base runs first, then the replacements in the order written. In every constructor, a field (explicit or implicit, data or proof) whose type mentions a replaced field must be named too: if it's shared, that's `E-RECORD-UPDATE` ("updating `n` needs `xs` updated too"); if it's implicit or one constructor's own, `E-RECORD-UPDATE` ("`n` can't be updated on every `Labelled`", with a note naming the constructor and field). A field that isn't shared is `E-UNKNOWN-FIELD` ("`Shape` has no shared field `text`"), one no constructor has is "`Shape` has no field `colour`", and one given twice is `E-RECORD-FIELD`. Indexed families are refused (`E-RECORD-UPDATE`). It's elaborated as `let`s and a `match` on the base, so `{ a | xs = ys }` with `ys: Vec Nat (Sized.n a)` checks, and the base may be any expression. Record updates are unchanged. In a theorem's statement, bracket the update (`({ c | id = x }).id = x`), since `{` there starts an effect row. Examples: `examples/accept/shared-field-update.sw`, `examples/reject/shared-field-update-*.sw`; docs/proposals/variant-fields.md §6.
- **Update lemmas.** On an unknown value an update doesn't compute (it's a `match` on the value), so `({ c | id = x }).id = x` isn't `byComputing`. Instead, each shared field `f` that an update can replace gets, for each shared field `g`, the theorem `T.f.update.g`, reading `g` after `f` is updated: with `type Shape = | Dot (ref: Nat) (id: Text) | Circle (ref: Nat) (id: Text) (text: Text)`,

  ```
  theorem Shape.ref.update.ref ∀ (x: Shape) (ref: Nat): ({ x | ref = ref }).ref = ref
  theorem Shape.ref.update.id ∀ (x: Shape) (ref: Nat): ({ x | ref = ref }).id = x.id
  ```

  and likewise `Shape.id.update.ref` and `Shape.id.update.id`; a type's parameters are implicit (`[a: Type] → (x: Tagged a) → (tag: a) → …`). `rewrite Shape.ref.update.id then byComputing` proves `({ s | ref = s.ref + 1 }).id = s.id`, finding any update of `ref` written anywhere (two updates of the same fields are equal, docs/proposals/variant-fields.md §6.5), and nested updates `{ { s | ref = 0 } | id = t }` take one lemma each. An update of several fields at once, `{ s | ref = 0, id = t }`, is a different term, which these don't match (`E-REWRITE-NOTHING`); split on the value (`cases`) there. When updating `f` forces other shared fields (`xs: Vec Nat n` for `n`), `T.n.update.g` updates them all, `({ x | n = n, xs = xs }).g`. Only a data field whose type mentions no field is read back: after `{ x | xs = ys }`, `xs` has type `Vec Nat ({ x | xs = ys }).n`, not `Vec Nat x.n`, so there's no `T.xs.update.xs`; a proof field, which isn't unfolded, isn't read either. There are none when updating `f` would need an implicit field or one constructor's own field replaced, nor for records (`({ p | x = 1 }).x = 1` is `byComputing`), indexed families (which can't be updated) or propositions. They're generated with the type, checked by the kernel like any theorem, and hover shows them; the names can't be written as declarations (`theorem Shape.ref.update.id` is `E-PARSE`). Example: `examples/accept/shared-field-update-lemmas.sw`; docs/proposals/variant-fields.md §6.6.
- **Order of effects**: in a computation, field expressions run in the order written, then the record is built; an update's base runs once, first.
- **`==`** works on a record whose fields are all data with `DecEq` (none depending on another), or proofs of any proposition about the parameters and the data fields (left out of the comparison: `type Dial (highest: Nat) = { position: Nat, inRange: position <= highest }` and `type Weight = { grams: Nat, ok: 1 ≤ grams ∧ grams ≤ 30000 }` get `==`, and so does a record holding a `Weight`; D4187, `examples/accept/eqeq-checked-field.sw`). Two values with the same data are equal whatever their proofs, since two proofs of one proposition are interchangeable ([Proof irrelevance](core.md#proof-irrelevance)); only a proof field whose type mentions an earlier proof field stops it. A `DecEq` instance is derived when the record is declared, as for other data types (see the operator table). Otherwise it's `E-INSTANCE-NONE`, with a note saying why; declare an instance (`instance T.instDecEq: DecEq T := { decide = … }`) instead.
- **A value is its fields** (record eta; docs/proposals/record-eta.md, stages 1 and 3, D2499): for a type with one constructor and no indices, in `Type`, not recursive, with at least one field that isn't a proof, and not an interface, an unknown value is its constructor applied to its fields. So `{ row = p.row, column = p.column } = p`, `(p.fst, p.snd) = p` and `MkWrap w.n = w` are `byComputing`, and a function that matches such a value computes on an unknown one: with `swap` defined by `| (x, y) => (y, x)`, `swap (swap p) = p` and `(swap p).fst = p.snd` are `byComputing`. It holds whether the type was declared with braces or with `|` (`Pair`, `Char`, `Text`, `Wrap`). A recursive type (`| More (head: Nat) (rest: Nat → Stream)`), one whose fields are all proofs, and interface dictionaries don't have it, and two different unknowns are never equal by it (`examples/accept/eta-by-shape.sw`, `examples/reject/eta-by-shape-*.sw`). `T.ext` (next) is for values whose field equalities aren't `byComputing`.
- **`T.ext`** is generated for a record, as a checked theorem: two values are equal when their data fields are. `theorem Dial.ext [highest: _] (x: Dial highest) (y: Dial highest) (positionEq: x.position = y.position): x = y`, with one hypothesis `fEq: x.f = y.f` for each data field `f` and none for proof fields (any two proofs of one proposition are equal). It's there when the data fields don't depend on earlier fields (functions are fine), and no proof field's type mentions an earlier proof field; otherwise `T.ext` is an unknown name. A record with no data fields gets `T.ext x y: x = y`. A `T.ext` written in another namespace than its type clashes with the generated one (`E-EXTENSION-CLASH`). Interfaces, propositions and indexed records get none. The library's records (`Mod`, `Set`) have none generated; `Mod.ext` is written by hand. A `theorem T.ext` of your own in the same module is used instead, with no error (`examples/accept/record-ext.sw`). `stitchwort doc T` lists a project record's generated `T.ext` among its members with `(generated)` and its statement, and `stitchwort doc T.ext` shows it on its own.
- **`T.iso`** is generated for a record, and for any type with one constructor and no indices, in `Type`, whose fields are all data, none depending on an earlier one (D4016, docs/proposals/iso-transport.md §2; `examples/accept/derived-iso.sw`): its isomorphism with the tuple of its fields, `Point.iso: Iso Point (Rat, Rat)` for `type Point = { x: Rat, y: Rat }`, with both round trips proved (`Iso`, `import Std (Iso)`, is in the core). The tuple nests to the right as tuple syntax does (`(A, B, C)` is `(A, (B, C))`), one level: a field that is a record stays one (`Segment.iso: Iso Segment (Point, Point)`). One field gives that field's type (`GuardId.iso: Iso GuardId Nat` for `type GuardId = new Nat`); the type's parameters are implicit (`Box.iso: [a: Type] → Iso (Box a) (a, a)`); an implicit field is a component like the others. So `VectorSpace.transport Point.iso` and the other `transport` functions need nothing written. None is generated for a type with a proof or type field (an isomorphism with the tuple of its data would lose it), with several constructors, indices or no fields, or for an interface or an abstract type; naming one is `E-UNKNOWN-NAME`, which says why. A member already called `iso`, a field or the module's own `def T.iso`, replaces it.
- **A record of propositions is decided** when each of its fields can be (SW-1015): `type Small (n: Nat): Prop = { below: n < 10, notZero: n ≠ 0 }` gets a derived `instance` returning `Decidable (Small n)`, so `byDecision`, `auto`, `if h: Small n` and the counterexample search (`stitchwort audit`, a failing proof's note) decide it, as they decide `And`. The decision is written test first, as a hand-written instance is: its `holds` is `Small.%holds n`, the fields' decisions' tests joined by `&&` (the later ones run only once the earlier hold), with `Small.%holdsSound` and `Small.%holdsComplete` as the proofs and `Small.%holdsReads`, `Small.%holdsReadsFalse` as its readings (Readings, below), so `(decision).holds = True` is taken apart, built and read as the record (`h.below`, `| { below, notZero }`, `h.read`), and the test computes where the fields' decisions do. Each field is decided by what `if h:` finds for its type where the record is declared: an instance above it in the module, or in a namespace it uses. A field whose proposition nothing decides for unknown arguments (one defined by recursion on a list, say) needs a decision written for it first, an `instance` returning `Decidable …`; until then the record has none, and the error where one is wanted names the proposition that stopped it. Nor is one derived when a field's type mentions an earlier field, or for a record defined together with other types (`examples/accept/derive-decidable-record.sw`; the trip journal's `WellFormed`, `examples/projects/accept/trip-journal`).
- **After a declaration's `:` or an arrow**, `{` starts an ability row when a type follows the braces (`{IO} Nat`). Otherwise it's a record, so a theorem's statement may start with a literal or an update: `theorem t (p: Person): { p | age = 3 }.age = 3`, or `(p: Person) -> { p | age = p.age } = p`. Braces holding an `=` are always a record, since a row never holds one (SW-1015, `examples/accept/record-in-statement.sw`).
- At the JS boundary a record is a plain object with its fields as keys, in declared order, and no `tag` (DESIGN.md §12); a one-field record with `@[js.unboxed]` is its field's value instead (Microtypes). A proof field has no key. A record passed in has each proof field re-established by a decision procedure once the fields it's about are decoded, and is refused with `StitchwortInputError` if it doesn't hold (``s: proof field `ok` (`List.length items = size`) doesn't hold``); a property of that name passed in anyway is ignored, not trusted. A proof field with no decision procedure (a `∀` over a function's results, say) makes an export taking the record `E-EXPORT` (docs/proposals/records.md §11.3; `examples/extract/records.sw`).

### Field defaults

A record's field, or a constructor's explicit field, may have a default value, written after `:=` (docs/proposals/named-arguments.md §5.1). A record literal, a named construction or a constructor applied with named arguments may then leave that field out.

```
type RangeOptions = {
  start: Nat := 0,
  stop: Nat,
  step: Nat := 1
}

def small: RangeOptions := { stop = 10 }                   -- start = 0, step = 1
def evens: RangeOptions := { stop = 10, step = 2 }

type Sized = {
  size: Nat := 8,
  cells: Vec Bool size := Vec.replicate size False         -- uses the actual `size`
}

type Shape =
  | Circle { radius: Nat, id: Text := "anonymous" }
  | Square (side: Nat) (id: Text := "square")

Circle { radius = 1 }      -- a Shape: id is "anonymous"
Circle 1 "a"               -- positional: every field
Square 3                   -- positional: trailing defaults filled (D3997)
Circle (radius := 1)       -- named arguments fill defaults too (D2485)
Square (side := 2)         -- the same for a constructor declared with brackets
```

- **What may be left out.** A field with a default, and in a literal or a named construction a proof field, which is found from the facts ([Records](#records)); leaving out any other is `E-RECORD-FIELD`, with a note naming the fields that have defaults. `{}` is a literal of a record whose fields all have defaults, and `C {}` a construction of a brace-declared constructor whose fields all have defaults (an empty declaration `| C {}` is `E-PARSE`). A positional call fills the explicit fields in order, as before, and fills the trailing fields it doesn't reach when they all have defaults (`Square 3` is `Square 3 "square"`, D3997, SW-1662); a default before a field without one is given by position (`C 5 "x"`), and `C 5` is still a function waiting for the second field. A constructor used as a function value (`xs.map Square`) is unchanged: a function of every explicit field. Named arguments ([Named arguments](#named-arguments)) on a constructor fill the defaults, as they do for a `def`'s parameters, when they name some of the explicit fields, positional arguments fill the fields without defaults in order, and every field left out has a default (`Square (side := 2)`; with another field left out the call is a function waiting for it, as before). An update `{ r | a = 5 }` keeps the other fields' values (a default is how a value is built, not a computed property), and patterns are unchanged: without `..` they name every field.
- **What a default may use**: the type's parameters, the fields before it (implicit ones too), and anything in scope at the declaration. A later field is `E-UNKNOWN-NAME`, with a note. It must be pure, and so finish: an operation is `E-ABILITY`, and calling something `Partial` is `E-PARTIAL`. So when a default is computed, and how often, can't be seen. A default may still be a function that performs operations when called (`onDone: Nat -> {IO} () := n => IO.print "done"`).
- **Checked for any earlier values.** A default is checked once, at the declaration, for every value of the fields before it, since a literal may give them: `ok: size = 8 := byComputing` after `size: Nat := 8` is `E-REFL`. A later field's type may mention a defaulted field, and the default computes there: `{ cells = Vec.replicate 8 False }` checks for `Sized`.
- **Leaving a field out commits to its default.** Nothing is inferred from the other fields: with `size: Nat := 0`, `{ cells = threeCells }` is `E-TYPE-MISMATCH`, with a note that `size` is left out and is `0`.
- **Run order.** In a computation, the fields given run once, in the order written, then the record is built, and the defaults use their results: with `type Twice = { x: Nat, twice: Nat := x + x }`, `{ x = readNat() }` reads once. In pure code, a given field that a default uses is bound by a `let` first (unless it's a variable or a literal), so it isn't computed twice.
- **Identity.** Each default is a generated definition, `RangeOptions.step%default` (for a constructor's field, `Shape.Circle.id%default`), taking the parameters and earlier fields it needs. A literal that leaves a field out calls it, so `{ stop = 10 }` equals `{ start = 0, stop = 10, step = 1 }` (`byComputing` proves it), but the two have different hashes. Defaults aren't part of the type's hash: changing one changes the hashes (and reruns the tests) of exactly the literals that leave that field out. A literal that gives every field is the same term, with the same hash, as before the type had defaults. These names can't be written in source.
- **Where defaults can't go.** A function type's parameter (`(f: (step: Nat := 1) -> Nat)`), a lambda's, or an implicit or `auto` parameter is `E-PARSE` ("only a definition's parameter or a field can have a default value"); an implicit constructor field can't have one; an interface's methods can't (`E-FIELD-DEFAULT`). A definition's explicit parameters can: see [Parameter defaults](#parameter-defaults).
- **A default that names a definition of its module** makes the type depend on it, so that definition can't mention the type (`E-MUTUAL-KIND`, as for any cycle between a data type and a definition).
- **At the JS boundary**, an export's parameter may leave a defaulted field out, and the decoder fills it by running the default, in field order, from the fields before it (given or defaulted). A result always has every field. So the TypeScript declarations have two shapes (D1101): `RangeOptions`, complete, for results, and `RangeOptionsInput`, with the defaulted fields optional, for parameters. Every type that holds one, anywhere in its fields, has an input shape too (`type Job = { name: Text, options: RangeOptions }` gives `JobInput`, with `options: RangeOptionsInput`), and a type argument is written with its input shape (`BoxInput<RangeOptionsInput>`):

  ```ts
  export type RangeOptions = { readonly start: bigint; readonly stop: bigint; readonly step: bigint };
  export type RangeOptionsInput = { readonly start?: bigint; readonly stop: bigint; readonly step?: bigint };
  export declare function widen(options: RangeOptionsInput): RangeOptions;
  ```

  Only a *missing* own property asks for the default. A property that is present is decoded as given, `undefined` included: for a field that isn't an `Option`, `undefined` is refused like any wrong value (`options.step: expected a non-negative bigint`), and an inherited property is refused as for any field. A defaulted `Option` field has three meanings (D1114): with `colour: Option Text := Some "blue"`, `{}` is the default, `{ colour: undefined }` is `None`, and `{ colour: "red" }` is `Some "red"` (`null` is still refused). Its input type is `colour?: string | undefined`, and on output it is always present, `colour: string | undefined`, `None` as `undefined`, so a value passed back in keeps its `None`. An `Option` field without a default keeps the encoding below: a missing property and `undefined` are both `None`, and `None` is no property. `@[js.optional]` on a field with a default is `E-ATTRIBUTE`. An input shape's name must be free: another type at the boundary called `RangeOptionsInput` is `E-EXPORT`. A `@[js.unboxed]` record is its field's value at the boundary, so its own default never applies there.

Examples: `examples/accept/field-defaults.sw`, `examples/reject/field-default-*.sw`, `examples/extract/field-defaults.sw`. Design: [named-arguments.md](proposals/named-arguments.md) §5.1 to §5.3.

### Parameter defaults

An explicit parameter of a `def` or `theorem` header, top-level or local, may have a default value, written after `:=` (docs/proposals/signature-defaults.md):

```
def makeBooking (id: Text)
    (start: Float := 0.0)
    (duration: Float := 60.0)
    (room: Option Text := None): Booking :=
  { id, start, duration, room }

test "a short booking" := makeBooking "a" (duration := 30.0) |> .duration == 30.0
test "every booking" := ["a", "b"].map makeBooking |> .length == 2
```

- **Given by name only.** Positional arguments skip a defaulted parameter, so adding a default never moves a positional argument: `makeBooking "a" (duration := 30.0)`. A positional argument written after the header's parameters ran out, in a call that left a default out, is `E-DEFAULT-POSITIONAL` (`scaler 5 3` with `def scaler (base: Nat) (factor: Nat := 1): Nat -> Nat`), with both fixes: `scaler 5 (factor := 3)`, or `(scaler 5) 3`, whose brackets finish the call before `3` is applied.
- **Every written call fills the defaults it doesn't name**, at the end of the call: a bare name (`makeBooking` is `id => makeBooking id 0.0 60.0 None`, so `.map makeBooking` works), dot notation (`clip.trimmed`), a method section (`.trimmed`) and a pipe (`clip |> Clip.trimmed`). A required parameter left out before the last given or defaulted one makes the call a function of it, with its name (`range 0` is `stop => range 0 stop 1`); one after it stays to currying. A function's type is still the full arrow, defaults included; to pass the function with a default open, write the lambda (`start stop step => range start stop (step := step)`).
- **What a default may use**, and when it is checked, are as for fields: the parameters before it (a later one is `E-UNKNOWN-NAME`, with a note), checked once at the declaration for any values of those (`(ok: size = 8 := byComputing)` after `(size: Nat := 8)` is `E-REFL`), and pure (`E-ABILITY`, `E-PARTIAL`). It can't use the definition, or one defined together with it (`E-MUTUAL-SIGNATURE`).
- **Leaving a parameter out commits to its default** before the arguments are checked: with `def sized (n: Nat := 3) (xs: Vec Nat n)`, `sized two` (`two: Vec Nat 2`) is `E-TYPE-MISMATCH`, with a note that `n` is left out and is `3`; `sized (n := 2) two` checks. A written argument a default uses is computed once: bound by a `let` first unless it's a variable, a name or a number.
- **Identity.** Each default is a generated definition, `range.step%default`, taking the earlier parameters it needs; a call that leaves the parameter out calls it, so `range 0 10` equals `range 0 10 (step := 1)` (`byComputing` proves it) with a different hash. Defaults aren't part of the definition's hash: changing one changes the hashes of exactly the calls that leave it out, and a call that names every default is the term it was before the defaults were added.
- **Not yet**: an `export def` with a default is `E-EXPORT` (JS callers will get an options object).
- **Editor.** Hover shows the header as written, defaults included, and completing a parameter's name shows its default (`step := 1`).

Examples: `examples/accept/param-defaults.sw`, `examples/projects/accept/param-defaults-across-namespaces`, `examples/reject/param-default-*.sw`.

## Numbers in an `export`

An exported `Nat` or `Int` crosses the JS boundary as a `bigint`. To take or return a plain JS `number`, use the library's `SafeNat` or `SafeInt` (`std/Int/Safe.sw`, SW-337) as the parameter or result type:

```
import Std (Option, SafeNat)

export def addSafe (a: SafeNat) (b: SafeNat): Option SafeNat := SafeNat.ofNat (a.value + b.value)
```

```ts
export declare function addSafe(a: number, b: number): number | undefined;
```

- **They are records.** `type SafeNat = { value: Nat, fits: value <= 9007199254740991 }` and `type SafeInt = { value: Int, fits: Int.natAbs value <= 9007199254740991 }`: a number and a proof that it's at most 2^53 - 1 in magnitude, the largest whole number a JS `number` holds exactly (`Number.MAX_SAFE_INTEGER`). In Stitchwort they're ordinary records, so `n.value` is the `Nat` or `Int`; `SafeNat.ofNat` and `SafeInt.ofInt` give `Some` when a number is within the bounds, and the `fits` proof is what a function builds by comparing, as above.
- **Numerals.** A numeral checked against `SafeNat` or `SafeInt` is the record with that value, its bound checked by computing it, so no proof is written: `{ bytes = 10, offset = -3 }` for `{ bytes: SafeNat, offset: SafeInt }`, and `(10: SafeNat)` is `{ value = 10, fits = byComputing }` (SW-354). A negative numeral is a `SafeInt` as it is an `Int`. One beyond 2^53 - 1 in magnitude (`9007199254740992`), or a negative `SafeNat`, is `E-SAFE-LITERAL`. Only an expected `SafeNat` or `SafeInt` makes a numeral one; in a comparison beside one, the numeral takes its type. They have no arithmetic: compute on `.value`. In JS such a value is a plain `number`. Examples: `examples/accept/safe-literals.sw`, `examples/reject/safe-literal-*.sw`.
- **Arithmetic** (`std/Int/Safe.sw`). `a.add b`, `a.mul b` and `SafeNat.sum numbers` give an `Option SafeNat`: `None` when the answer is over 2^53 - 1. `a.sub b` is `None` when `b` is the larger, where `Nat`'s `-` would stop at 0. `SafeNat.ofBounded n h` takes a number with a proved bound of its own (`h: n ≤ k`, with `k` at most 2^53 - 1, which is found by computing) and needs no `Option`: `SafeNat.ofBounded weight.grams weight.ok.right` for a weight proved at most 30,000, or a price with a lemma that bounds it, so a computed `Nat` can go into a `@[json]` record as a JSON number. `==`, `<`, `≤` and `Ord.max` compare the values. Each operation has three laws, named alike: `SafeNat.addFits` (within the bound it is `Some` of the sum), `SafeNat.addNone` (over it, `None`) and `SafeNat.addSome` (what it found is the sum); `SafeNat.ofNatOfBounded` says `ofBounded` is what `ofNat` finds.
- **Decoding is checked.** A JS argument must be a `number` that is a whole number from 0 to 2^53 - 1 (`SafeNat`) or from -(2^53 - 1) to 2^53 - 1 (`SafeInt`). A `bigint`, a string, `NaN`, an infinity, a fraction and a whole number out of range are refused with `StitchwortInputError`: `a: expected a number`, `a: expected a whole number`, `a: expected a whole number from 0 to 9007199254740991`. A whole `number` beyond 2^53 - 1 may have been rounded already, so it's out of range, not repaired. `-0` is read as 0.
- **Encoding is exact**, because the type bounds every value of it, so a function can't return a number a JS `number` can't hold: it has to show (`fits`) that it fits, or return `None`.
- **Everywhere a type goes**: inside lists, `Option`, data types and records, with the path to the problem as for any input. `Nat` and `Int` are unchanged and remain `bigint`.
- **Only the library's types.** A program's own record called `SafeNat` is an ordinary record. The JS codec is used only for the library's exact declarations, by content hash.

Example: `examples/extract/safe-numbers.sw`. See DESIGN.md §12.

A `Float` crosses as a `number`, any `number`: `NaN`, the infinities and `-0` included, and a `bigint` or a string is refused (D685). It needs no wrapper, since every double is a `Float`. A program that needs finite input checks it on its own types (D702): with `if h: ...` in its code, or with a record such as `{ time: Float, finite: Float.isFinite time = True }` as the parameter, whose proof field is checked when JS passes one in, as every record's are ([Records](#records)). Inside Stitchwort an erased proof checks nothing at run time: only code that computes it does. Example: `examples/extract/floats.sw`.

A `Rat` crosses as the record it is, `{ readonly num: bigint; readonly den: bigint }`, in lowest terms with the sign on `num`. One passed in is checked like any record: a `den` of 0 or a pair not in lowest terms (`{ num: 2n, den: 4n }`, `{ num: 0n, den: 5n }`) is refused, ``a: proof field `reduced` (`Nat.gcd (Int.natAbs num) den = 1`) doesn't hold``, never normalised, so `==` and the theorems about `Rat` hold of what JS passes (SW-6230).

## `Option` in an `export`

An `Option T` crosses the JS boundary as `T | undefined` (D582):

```
import Std (Nat, Option, Text)

type Profile = { name: Text, nick: Option Text }

export def withNick (p: Profile) (n: Option Text): Profile := { p | nick = n }
export def halve: Option Nat -> Option Nat
  | None   => None
  | Some n => Some (n / 2)
```

```ts
export type Profile = { readonly name: string; readonly nick?: string };
export declare function withNick(p: Profile, n: string | undefined): Profile;
export declare function halve(arg0: bigint | undefined): bigint | undefined;
```

- **Decoding.** `undefined` is `None`; any other value is decoded as a `T` and is `Some` of it. `null` is refused (`n: expected a value or undefined, not null`), not read as `None`.
- **In a record's field** the property is optional, `nick?: string`: a missing property is `None` too. Encoding `None` leaves the property out, not set to `undefined`, so the declarations type-check under `exactOptionalPropertyTypes` as well as `--strict`. A record's other fields are still required, and an inherited property is still refused.
- **Everywhere else**, in arguments, results, list elements (`(bigint | undefined)[]`), a constructor's fields and the arguments of parameterised types, it is `T | undefined`.
- **Nested.** Only the outermost `Option` is `T | undefined`: `Option (Option Nat)` is `Option<bigint> | undefined`, where the inner `Option<bigint>` is the tagged object `{ $tag: "None" }` or `{ $tag: "Some", value }`, so `Some None` and `None` stay distinguishable.
- **Inside `Option`**, a `SafeNat` is a `number` (`number | undefined`), and a record's proof fields about an optional field are checked after it's decoded.

Example: `examples/extract/options.sw`. See DESIGN.md §12.

## `Map Text V` in an `export`

A `Map Text V` crosses the JS boundary as a plain object, a dictionary from string keys to `V` (D651, D665):

```
import Std (List, Map, Nat, Text)

type Person = { name: Text, age: Nat }

export def ages (people: Map Text Person): Map Text Nat := people.map (p => p.age)
export def bump (scores: Map Text Nat) (who: Text): Map Text Nat := scores.insertWith who 1 Nat.add
```

```ts
export type Person = { readonly name: string; readonly age: bigint };
export declare function ages(people: { readonly [k: string]: Person }): { [k: string]: bigint };
export declare function bump(scores: { readonly [k: string]: bigint }, who: string): { [k: string]: bigint };
```

- **Decoding** reads the object's own enumerable string keys (`Object.keys`) and decodes each value with `V`'s codec; the map is built with the library's own `Map.fromList`, so its keys are in order as in any map. Symbol keys, inherited properties and non-enumerable ones are not entries. A key that is a lone surrogate is refused, like any `Text`.
- **A plain object is required.** `null`, a primitive, an array, a JS `Map`, a `Date` or a class instance is refused (`scores: expected a plain object, not a Map, a class instance or another kind of object`), since reading no keys from it would silently give an empty map. An object made by `{}`, `JSON.parse` or `Object.create(null)` is plain; so is one from another realm (a `vm` context, an iframe).
- **Awkward keys are data.** `__proto__`, `constructor`, `toString` and the empty string are entries like any other, on input (an own `__proto__` property, as `JSON.parse` makes) and on output. Encoding defines each key as an ordinary data property on a fresh `{}`, so no prototype is set and no setter runs.
- **Encoding** gives a plain object (prototype `Object.prototype`) with the entries in key order, which is `Text`'s order, by code point. JS lists keys that are array indices (`"9"`, `"10"`) first, in numeric order.
- **In TypeScript** the type is an index signature, `{ readonly [k: string]: V }` as a function's parameter and `{ [k: string]: V }` in a result and inside a data type's declaration (like lists: `readonly` only where it helps a caller; `readonly` on an index signature never affects assignability, but a list inside it would), the same as `Record<string, V>`, so an app's `Record<SpeakerId, V>` (a flavoured or branded string key) is accepted as an argument and a result assigns back to it. An `interface` with known keys isn't an index signature in TypeScript; a `type` alias is.
- **Nesting**: `V` can be a record, a list, an `Option` (`{ readonly [k: string]: bigint | undefined }`) or another `Map Text _`.
- **Only `Text` keys**, ordered by `Text`'s own order, or a microtype's (a `@[js.unboxed]` record over `Text`, see Microtypes) in its derived order, which is the same. Any other `Map` in an export is `E-EXPORT`: "only maps from `Text`, or from a `js.unboxed` record over `Text`, cross, as plain objects".

Example: `examples/extract/dictionary.sw`. See DESIGN.md §12.

## Attributes

An exported data type crosses to JavaScript as `{ $tag: "Ctor", …fields }`: the property `$tag` holds the constructor's name, and each field's key is its name, with each `'` as `$`. Attributes, written `@[name "argument", …]`, set another form where the type is declared, to match a wire format an app already has (docs/proposals/attributes.md):

```
@[js.tag "type"]
type Shape =
  | @[js.name "DOT"] Dot
  | @[js.name "CIRCLE"] Circle (radius: Nat) (@[js.name "center_x"] centerX: Nat)

type Drawing = { @[js.name "type"] kind: Text, shapes: List Shape }
```

```ts
export type Shape =
  | { readonly type: "DOT" }
  | { readonly type: "CIRCLE"; readonly radius: bigint; readonly center_x: bigint };
export type Drawing = { readonly type: string; readonly shapes: Shape[] };
```

| Attribute | On | Meaning |
|---|---|---|
| `js.tag "KEY"` | a data type (not a record) | the key of the property that says which constructor an object is, instead of `$tag` |
| `js.name "NAME"` | a constructor | its tag value, instead of its name |
| `js.name "NAME"` | a constructor's or a record's field | its key, instead of its name |
| `js.optional` (no argument) | a constructor's field of type `Option T` | an optional property `f?: T`, instead of `f: T \| undefined` |
| `js.enum` (no argument) | a data type whose constructors have no fields | a plain string, one per constructor (its name, or its `js.name`), instead of an object |
| `noReceiver` (no argument) | a definition | in a type's namespace, a function that isn't called with `.` or `|>`, so it may take the type's value after another parameter without the warning `L-RECEIVER-FIRST` |
| `reading` (no argument) | a theorem `test ↔ P` (or `test = False ↔ P`) | facts about `test` are taken apart, built and read as `P` (see [Readings](#readings-reading-and-read)) |
| `walk` (no argument) | a theorem `R … (() => f x…) post` in a walk family | the lemma every walk uses for a call of `f` in that family, one per function and family; for a two-run family, one per pair of functions, and a run it leaves open (a variable: "any parser") counts as every function, so `(fail, any)` and `(fail, bump)` overlap and the second is `E-WALK-LEMMA` (see [`byWalking`](#bywalking)) |
| `walk.bind`, `walk.done`, `walk.weaken` (no argument) | a theorem about `() => j (p())`, `() => x`, or a weaker post | declares a walk family: its lemma for a bind, a value, and weakening a post (see [`byWalking`](#bywalking)) |
| `time "f"` | a theorem `∀ … => T ≤ g …` | `g` is `f`'s time function, `f.time`: a bound, proved for every representative of a quotient `f` computes with (see [Declared times](#declared-times-time)) |
| `nativeTime "f"` | a definition in the standard library | it is the trusted time of `f`, a definition the runtimes replace with a native (an `Array` operation): `f.time` is what the native costs, not proved (see [Time functions](#time-functions)) |
| `allow "LINT"` | a definition, an exported definition or a theorem | the lint of that name doesn't report on it; `allow` may be written once per lint (see [Lints](#lints)) |
| `tailrec` (no argument) | a definition, an exported definition or a local definition | every recursive call of it is a tail call, so it runs as a loop on every backend (see below) |
| `js.unboxed` (no argument) | a record without parameters with exactly one field that has a property | its field's own JS form (`string` for a `Text`), instead of an object; in TypeScript, `type T = string` (see Microtypes) |

- **Where they go.** Before a declaration (on the line or lines before `type`, or on the same line), after a constructor's `|`, and inside a field's brackets or before a record field's name. Several are written `@[a "x", b "y"]` or `@[a "x"] @[b "y"]`; order doesn't matter. A group may span lines, and its `]` may be at the start of a line. An attribute group always belongs to the next declaration, whatever it is.
- **Arguments** are plain strings (no `${…}`), used exactly: no `$` for primes, nothing added. Any non-empty string works, `"0"`, `"a-b"` and `"__proto__"` as a tag value included; quotes and other characters are escaped correctly in the JS and the `.d.ts`.
- **Checked.** Tag values must differ, and a constructor's keys must differ from each other and from the tag key; no key may be `__proto__` (assigning it sets an object's prototype): `E-JS-NAME-CLASH`. A type with attributes is checked where it's declared. One without is checked when an export reaches it, so a field called `__proto__` needs a `js.name` only in a type that crosses. A field called `tag` keeps the key `tag`.
- **Optional properties.** `@[js.optional]` on a constructor's field written with the type `Option T` makes it `readonly f?: T`, as a record's `Option` fields already are: a missing key or `undefined` is `None`, a present value is `Some`, `null` is refused, and an encoded `None` leaves the key out. It is `E-ATTRIBUTE` on a field of any other type (including a type parameter that is an `Option` somewhere), on a record's field (those are optional already), on a field with a default (a missing key is already its default, see [Field defaults](#field-defaults)), on a proof or type field, on a constructor, a type or anywhere else, written twice, or with an argument.
- **String unions.** `@[js.enum]` on a data type whose constructors have no fields makes it cross as a string, not an object; `@[js.name "…"]` on a constructor chooses its string (without it, the constructor's name):

  ```
  @[js.enum]
  type Label =
    | @[js.name "IMPORTANT"] Important
    | @[js.name "SLIDE_TEXT"] SlideText
  ```

  ```ts
  export type Label = "IMPORTANT" | "SLIDE_TEXT";
  ```

  Decoding accepts exactly the listed strings: any other string, a non-string, or the old object form `{ $tag: … }` is refused (`label: expected "IMPORTANT" or "SLIDE_TEXT", not "important"`). It works in every position: a record's field, inside `Option` (`f?: Label`), a list, a map, a constructor's field (with `js.optional`), a function's argument or result. Fields that have no property in JS (a proof, a type) and a type's parameters don't count. It is `E-ATTRIBUTE` on a record, on a type with no constructors, on a type with a constructor that has a field, together with `js.tag` (a string has no tag key), on a constructor or a field, with an argument, or written twice; two constructors with the same string, by name or by `js.name`, is `E-JS-NAME-CLASH`, and `@[js.name ""]` is `E-ATTRIBUTE`. **Against a TypeScript `enum`:** an app's `enum Label { IMPORTANT = "IMPORTANT", … }` member is assignable to the string union (so the app's values go straight into the exported functions), but a string, and so the generated union, is *not* assignable to the enum (tsc 7.0.2, `TS2322`: a result can't be assigned to a variable of the enum's type, and a generated record isn't assignable to the app's record whose fields are the enum). `` `${Label}` ``, the enum's template-literal type, is exactly the generated union, assignable both ways, so an app's type test compares against that (or maps its enum with it); `result as Label` is a cast that compiles.
- **Lists are mutable in declarations.** Every list in a data type's declaration is `T[]`, so an app's `{ xs: T[] }` and the generated type are assignable both ways (`readonly T[]` isn't assignable to `T[]`), and a function's list parameter is `readonly T[]`, which takes either kind. The codec copies arrays in and out, so the caller owns what it gets.
- **An `Array T` crosses as a list does**, as `readonly T[]` or `T[]`, its elements in order: the codec copies them into a new array going in and out of one coming back. Inside the generated code an array is a version array, so `set`, `push` and `pop` are O(1) on the newest version, and an older one still reads as it was (docs/proposals/arrays.md §4.3).
- **Only data fields have keys.** A proof field or a type field has no property in JS, so an attribute on one is `E-ATTRIBUTE`; so is one on a binder naming several fields, `(@[…] x y: Nat)`. The same logical field may have a different key in each constructor.
- **`@[tailrec]`** (docs/proposals/tailrec.md) before a `def`, an `export def` or a local `def` (on the line before it, or on the same line) says that the definition must run as a loop: every call it makes to itself must be a **tail call**, one whose result is the definition's result with nothing left to do after it returns. That holds through the arms of a `match` or a case tree, both branches of an `if`, `∧` and `∨` (on the right), the body of a `let`, the `match`es the compiler lifts out of the definition, a `decreasing` definition's recursion, and, in a block of effects, the last statement. Anything else that holds the call is `E-TAILREC`, and the label says what: `x + total xs` (an operand of `+`), `Nat.max x (biggest xs)` (an argument), `let r := f xs; r + 1` (a `let`), `[x, ..double xs]` (a constructor's field), `if f n == 0 then …` (a condition), `match f n with …`, `xs.map (y => f y)` (inside a function), `handle … with` (the handler waits), and in effects `let r := f n` followed by statements that use `r`. Only true tail calls count: `Cons x (map f xs)` is refused, with a note that `stitchwort run` and JavaScript build such lists without a frame per element but `@[tailrec]` doesn't promise it; carry the result in an extra parameter instead. Marking a definition that never calls itself is `E-TAILREC` too (it catches an attribute left behind when the recursion moved into a helper), and so is a call to another definition of a mutually recursive group that calls it back (not covered yet). The attribute is `E-ATTRIBUTE` on a theorem, an instance, a type synonym, a test, and on a local theorem. On `stitchwort run` and `--native` every tail call already reuses its frame; in JavaScript a marked definition becomes a `for (;;)` loop, and the generator fails with an internal error naming it if it can't, instead of using a frame per call (a body that binds effects is exempt: the effect runtime's loop runs it with no continuation pending per level). It changes no term and isn't part of any hash. Examples: `examples/accept/tailrec.sw`, `examples/extract/tailrec.sw`, `examples/reject/tailrec-*.sw`.
- **Marks: `@[json]`** (docs/proposals/deriving-from-shape.md §5) before a `type` gives the type its `Json.Codec` (`Std.Json`), written from the declaration, so `Json.encodeText value` and `Json.decodeText text` work on it with no conversion code. That every value is read back from its text is a theorem you can state for the type: from `Json.IsFaithful T` (that its JSON values are read back, proved from its fields'), `Json.Faithful.textReadBack` gives `Json.decodeText (Json.encodeText x) = Ok x`, with three checks of the type's shape by `byComputing` (`docs/guide/examples/desk.sw`, `Desk.fileReadBack`); a type that holds a map needs `Json.FaithfulAsText` instead. A record is a JSON object with a key per field; a type with constructors is an object with the key `tag` holding the constructor's name, then the constructor's fields; a `new` type is its contents. A field of type `Option T` is left out for `None` and may be missing or `null` when read; a field with a default (`fragile: Bool := False`) may be missing, and reads as the default, so an `Option` field with a default writes its `None` as `null` (and where its value could itself be `null`, as `null` or `[x]`); a type's parameters may be values (`type Bounded (max: Nat) = { value: SafeNat, ok: value.value ≤ max }`); keys the type doesn't have are skipped. A proof field (`ok: 0 < grams.value`; any field whose type is a proposition, whether or not it mentions another field) isn't written, and reading decides it again, refusing a value it doesn't hold for (`` `Weight` needs 0 < grams.value ``), so its proposition must be decidable. A type with parameters converts when each parameter's type does. A type may hold itself, with its own parameters, directly and inside `List` and `Option`, and marked types may hold each other in the same ways, declared in any order (and in different files of a namespace). Inside anything else (a `Map`, a pair, a list type of the file's own) that is `E-MARK-FIELD`, and so are `new` types that hold themselves or each other with no record or type with constructors between them, whose form would have no end. A marked type may be declared below the types that hold it, and an instance that decides a proof field (a `DecEq` of the file's own) below the marked type. Four attributes go with the mark: `@[json.name "post_code"]` on a field or a constructor is its key or tag in JSON; `@[json.tag "kind"]` on a type with constructors is the key that holds the tag; `@[json.text]` and `@[json.digits]` on a field of type `Nat` or `Int` say how a number of any size is written, as text (`"123"`, which every reader keeps exactly) or as a JSON number with all its digits (which readers that keep numbers as floats round past 2^53). **Only marked types convert**: a field whose type has no `Json.Codec` is `E-MARK-FIELD` at the field's type, naming the type and the way out (mark that type, or give it an instance by hand), and for a plain `Nat` or `Int` the ways out are `SafeNat` or `SafeInt`, `@[json.text]` and `@[json.digits]`. Also `E-MARK-FIELD`: `json.text` or `json.digits` on a field of another type, a mark's attribute on a proof field, a proof field whose fact has no `Decidable` instance, a default worked out from another field (`end: SafeNat := start`: a default is part of the type's JSON form, the same for every value), a data field whose type depends on another field (`i: Fin n.value`), and a field that holds the type itself inside anything but `List` and `Option`. A misused mark is found by `check`, not by `fmt`, which formats the file as written. Where a type that isn't marked is converted (`Json.encodeText plain`), `E-INSTANCE-NONE` has a note saying to mark it. `E-MARK-NAME-CLASH`: two fields of a constructor with one key, two constructors with one tag, or a field whose key is the tag key. `E-MARK`: the mark on an interface, a type with indices, an `auto` parameter or an implicit field, and `json.name` and the others on a type without `@[json]`. The instance is ordinary checked code, named so that source can't refer to it, made once the type and the instances the file declares are checked, so which fields are proofs and whether a field converts are read from the checked type, not from how the declaration is spelt; a type can have an instance written by hand instead (`instance Booking.json: Json.Codec Booking := …`), but not both. `json` is the only mark so far: a library can't declare its own yet. Examples: `examples/accept/json-marks.sw`, `examples/accept/json-quote-service.sw`, `examples/reject/json-mark-*.sw`. A `Map`'s keys are an object's keys, for a key type with a `Json.Key` instance: `Text`, and `Nat`, `Int`, `SafeNat` and `SafeInt` as their digits (`{"7": …}`; a key is text in JSON, so a plain `Nat` is exact there). A number key is read only as it is written (`"07"`, `"+7"` and `"-0"` are refused, so two keys are never one number). A key type of the program's own gets an instance in two lines: `instance ToolId.jsonKey: Json.Key ToolId := { toText = id => id.value.toText, fromText = text => (Json.Key.readNat text).map (value => { value }) }`. Laws: `Json.faithfulKeyNat`, `faithfulKeyInt`, `faithfulKeySafeNat`, `faithfulKeySafeInt`, each of which gives `Json.faithfulMap` for its maps.
- **Nowhere else.** An unknown attribute is `E-ATTRIBUTE-UNKNOWN` (with a suggestion), and a known one anywhere else (a theorem with any attribute but `reading`, a `def` or an export with a `js.…` attribute or `reading` (`noReceiver` and `tailrec` apply to a `def`, `tailrec` to an export), an instance, an interface, a type synonym, a test, an ability, a function's or a type's parameter, a lambda, a local definition that isn't `tailrec`, a namespace line), twice on one target, without its argument, or on a type with a built-in JS form (`Nat`, `Int`, `SafeNat`, `SafeInt`, `Bool`, `Text`, `Char`, `List`, `Option`) is `E-ATTRIBUTE`. A number or a second string as the argument is `E-PARSE`. Nothing is silently ignored.
- **Nothing changes inside Stitchwort.** Patterns, field access, `show`, `==` and proofs use the Stitchwort names, and attributes aren't part of content hashes, so changing one reruns no test.

Examples: `examples/extract/attributes.sw`, `examples/extract/app-types.sw`, `examples/extract/string-enums.sw`, `examples/extract/microtypes.sw`. See DESIGN.md §12.

## Lints

A lint is a style suggestion the checker makes about a declaration once it checks, with a fix (docs/proposals/lint.md). Each has a kebab-case name, used in configuration and `@[allow]`, and a code `L-NAME` (D3787). A lint reads names as the checker resolved them, so a program's own `Some` or `False` is never taken for `Option.Some` or `Bool.False`. The standard library has its own level table (`receiver-first` is an error there, so a library file that breaks it doesn't load) and is not otherwise linted yet.

| Name | Code | Default | Fires on | Fix |
|---|---|---|---|---|
| `match-some` | `L-MATCH-SOME` | warning | a lambda that only matches on its parameters (`x => match x with`, or `x y => match x, y with`, each parameter used only as its scrutinee), whose results are each `Some e` and whose last alternative is `_ => None`; also a definition's own arms of that shape over one argument (`def f: (x: A) → Option B \| p => Some e \| _ => None`, the one shape whose clause form keeps the definition's equations), and any `match x with` of one scrutinee, wherever it is written but as a definition's whole body (or one equation's; a lambda that is the whole body is left alone too, SW-7042), whose arms are all `Some e` or `None`, with some of each and none guarded; the `None` arms may be in any position with any pattern, as long as none of them takes a value that a `Some` arm below it matches (the patterns are disjoint, as `Zero` and `Succ above` are; a `None` arm below a `Some` arm it overlaps is fine), not in a theorem or a recursive definition, an instance, or a lambda's own body. A definition's whole body is left alone because the rewrite drops the definition's equations (`f.eq1`, …), which proofs rewrite with | `match some \| p => e`, the `Some`s and the last alternative dropped; for the arms, `def f: A → Option B := match some \| p => e` (the same term; not offered where the parameter's name is in the result type; where the doc comment has it, the binder stays: `def f: (x: A) → Option B := match some \| p => e`), for a `match x with`, `x \|> match some \| p => e` (the `Some`s and the `None` arms dropped; convertible, so `--fix` tries it first) |
| `matches` | `L-MATCHES` | warning | such a lambda, or such a definition's arms, whose last alternative is `_ => False`; not a definition's whole body (one `match`, or a lambda that only matches), which keeps its equations | `matches \| p => c`, the last alternative and each unguarded `=> True` dropped (`:= matches \|` for arms) |
| `match-lambda` | `L-MATCH-LAMBDA` | warning | any other such lambda, but not a definition's whole body (its equations would be restated) | `match \| p => e` |
| `forall-arrow` | `L-FORALL-ARROW` | warning | a statement written `A -> B` between propositions | `∀ _: A, B`; same term |
| `theorem-binders` | `L-THEOREM-BINDERS` | warning | a theorem whose statement starts with `∀` | the variables before the colon; same statement (the editor and `stitchwort sweep theorem-binders` offer it; `--fix` applies it in statements too) |
| `rewrite-then-computing` | `L-REWRITE-THEN-COMPUTING` | warning | `rewrite … then byComputing` where the rewrite already closes the goal | `then byComputing` dropped; same term |
| `rewrite-join` | `L-REWRITE-JOIN` | warning | `rewrite a then rewrite b` | `rewrite a, b`; same term |
| `rewrite-unneeded` | `L-REWRITE-UNNEEDED` | warning, faded | a `rewrite` step the refined guard makes unnecessary | the step dropped; same statement |
| `proof-chain` | `L-PROOF-CHAIN` | hint | an equality or `↔` chained by nesting `trans` (`Eq.trans`, `Iff.trans`) | none (write a `calc`) |
| `receiver-first` | `L-RECEIVER-FIRST` | warning (error in the library) | a function meant to be called with `.` whose main value isn't first | none |
| `import-shadow` | `L-IMPORT-SHADOW` | warning | a declaration of the module with a name an `import N (..)` of the same file also brings: the module's own comes first, so the imported one needs its full name. Not for the library's `import Std… (..)`, nor a name imported by listing (`import N (x)`: `E-IMPORT-CLASH`) | none |
| `import-twice` | `L-IMPORT-TWICE` | warning, faded | a name imported twice | none |
| `decreasing-unused` | `L-DECREASING-UNUSED` | warning, faded | a `decreasing` annotation the definition doesn't need | none |
| `facts-unused` | `L-FACTS-UNUSED` | warning, faded | an item of `facts` no step uses | none |
| `walk-unused` | `L-WALK-UNUSED` | warning, faded | an item of a `walk` no step uses | none |
| `rewrite-unused` | `L-REWRITE-UNUSED` | warning, faded | a rule of `rewrite repeatedly` that applies nowhere | none |
| `to-set` | `L-TO-SET` | warning | `Set.fromList xs` or `Map.fromList xs` (the library's, also after a `\|>`) where `xs` isn't a list literal | `xs.toSet`, `xs.toMap`, or the method section `.toSet` after a `\|>`; *convertible* (`List.toSet` is defined as `Set.fromList`) |
| `to-set-to-list` | `L-TO-SET-TO-LIST` | hint | `xs.toSet.toList`, `xs \|> .toSet \|> .toList` (also mixed, and `(xs.toSet).toList`), with `toSet` the library's `List.toSet` straight into `toList` the library's `Set.toList`; not a set used in between (`xs.toSet.insert 3 \|> .toList`), nor a user's own `toSet` or `toList` | none: `xs.unique` keeps each element once in first-occurrence order, where `toSet.toList` sorts the list and removes duplicates, so the order is the author's call (the same elements either way; `List.memUnique` takes the place of `Set.memToListFromList` in proofs) |
| `option-map` | `L-OPTION-MAP` | hint | a `match` on an `Option` with `None => None` and `Some x => e` (no guards, the pattern a plain variable) | `o.map (x => e')` when `e` is `Some e'`, else `o.flatMap (x => e)`; *convertible* (`Option.map` is defined by those alternatives) |
| `bool-compare` | `L-BOOL-COMPARE` | warning | `b == True`, `b == False`, `if c then True else False` and `if c then False else True`, where `True` and `False` are `Bool`'s and `c` is a `Bool` (an `if` on a proposition is left alone) | `b`, `!b`, `c`, `!c`; *proved equal* by `Bool.beqTrue`, `Bool.beqFalse`, `Bool.ifTrueElseFalse`, `Bool.ifFalseElseTrue` |
| `is-empty` | `L-IS-EMPTY` | warning | `xs.length == 0` or `0 == List.length xs`, with `length` the library's `List.length` | `xs.isEmpty`; *proved equal* by `List.lengthEqZeroIsEmpty` |
| `literal-division` | `L-LITERAL-DIVISION` | warning | `a / b` of two whole numerals where nothing fixes the type, so it is `Nat`'s division, which rounds down, and `b` doesn't divide `a` (`1 / 2`, `7 / 2`; not `6 / 3`); not where a type is written (`(7 / 2: Nat)`, a `Nat` result or parameter), nor with a variable, which fixes the type | none: `(a / b: Rat)` is the exact fraction and `(a / b: Nat)` says the rounding is meant; the two differ, so the choice is the author's |
| `literal-zero-divisor` | `L-LITERAL-ZERO-DIVISOR` | warning | a `/` or `%` whose right operand is a written zero, `0` or `0.0`, at any number type, not in a `test` (which can't take an `@[allow]`); not a divisor that is a variable or another numeral | none: `/` is total (D2469), so `/ 0` gives `0` on `Nat`, `Int` and `Rat` and an infinity or the NaN on `Float`, and `% 0` gives the dividend on `Nat` and `Int` and the NaN on `Float`; what to divide by instead is the author's |
| `numeral-wraps` | `L-NUMERAL-WRAPS` | hint | a numeral `k` (or `-k`) at `Mod n` for a known `n`, with `k` at or past `n`, which wraps (`(150: Mod 100)` is `50`); not one below `n`, nor at a `Mod n` whose `n` isn't a known number | none: write the value it wraps to, or `Mod.ofNat k` to say the wrap is meant |
| `spec-shape` | `L-SPEC-SHAPE` | warning | a theorem named `fSpec`, with `f` a function in scope whose result runs in a row with an ability, whose statement isn't `Effect.Always P (f …)` (or `Effect.AlwaysIn`): a `let` running `f` looks for `fSpec` for its fact and skips one of another shape, so the warning says so at the theorem. Not a theorem about a function with no abilities (`validSpec` as `x.valid = …`), nor a library unless `lint --std` asks | none: rename the theorem or restate it |
| `match-or-fail` | `L-MATCH-OR-FAIL` | hint | a `match h: o with` in an effectful definition, `None => Fail.fail msg` and `Some x => rest` in either order, with no guards and the library's `Fail.fail`, where `rest` never writes `h` and the checker finds that `let x := o.orFail msg` and `rest` check against the same goal: the `let` gives the lines below it the fact `o = Some x` unnamed, which `auto` finds (effectful-let-facts.md §6.5). Not where `h` is written in `rest`, even as `[p := h]` or a field's value (the hint never asks a proof the program gives by name to be left out), nor on a `Result`, an unnamed scrutinee, or where the rewritten form doesn't check | none: the term changes |
| `require-ensure` | `L-REQUIRE-ENSURE` | hint | a `let { proof = h } := Fail.require c msg` (`h` a name or `_`) where the rest never writes `h` and `Fail.ensure c msg` as a line followed by the rest checks against the same goal: it gives the lines below it the fact `c = True` unnamed, which `auto` finds. Not where `h` is written in the rest, or where the rewritten form doesn't check | none: the term changes |
| `nat-order` | `L-NAT-ORDER` | hint | an `if`'s condition, named (`if h: …`) or not, or a match guard, written `Nat.leq a b = True` or `Nat.leq a b = False`, with the library's `Nat.leq`; not a bare `Nat.leq a b`, a condition with more to it, a statement, or a program's own `leq` | none: `a ≤ b` (for `= True`) or `b < a` (for `= False`) is the same proposition but a condition on it is decided by another instance, so the term differs, and a named condition's proof has the other type (`examples/accept/lint-nat-order.sw`) |
| `generator-to-list` | `L-GENERATOR-TO-LIST` | hint | a comprehension's generator whose source is `xs.toList` for the library's `NonEmptyList.toList` (`for x in xs.toList`, also after `some` and in a later generator); not a `toList` outside a generator, another type's `toList`, or a program's own | `for x in xs`, the `.toList` dropped; same term, so every hash is kept (a generator reads a `NonEmptyList` through its `toList` first, SW-5653) (`examples/accept/lint-generator-to-list.sw`) |
| `lambda-brackets` | `L-LAMBDA-BRACKETS` | hint | a lambda parameter that is a tuple pattern in a pair of brackets of its own, `((a, b)) => e` (also `acc ((a, b)) => e`); not `(a, b) => e`, a typed pattern `((a, b): T) => e` or a pattern outside a lambda | `(a, b) => e`, the outer pair dropped; same term, so every hash is kept (`examples/accept/lint-lambda-brackets.sw`) |
| `redundant-brackets` | `L-REDUNDANT-BRACKETS` | hint | a pair of round brackets round one piece, an argument of a call or an operand of a binary operator, `chain`, `∈`, range, `↔` or `\|>`: a name (dotted or not), a number, text or character literal, a list or record literal, a tuple, an annotation or a pair of brackets; not round a call, a lambda, an operator expression, a section `(.f)`, a negative numeral, a prefix operator's operand, a head `(f) x`, a receiver `(x).f`, a list item or a pattern, `(at)` in a `rewrite` rule (where `at` is reserved), nor over several lines, with a comment inside, or without a blank or bracket on each side | the brackets dropped; same term, so every hash is kept (`examples/accept/lint-redundant-brackets.sw`) |
| `if-name-unused` | `L-IF-NAME-UNUSED` | hint | an `if h: cond then … else …` whose `h` nothing needs: neither branch mentions it, or it is only an item of an `arithmetic [...]` list (the bare `if cond` has the condition in scope unnamed, and `arithmetic` reads every fact in scope). Not where `h` is used any other way (an argument, `rewrite`, `match`, `cases h`; one `auto` could fill is not looked at), nor where the bare condition puts no proof in scope: in a definition that isn't `decreasing`, a condition read as a `Bool` (`a < b ∨ b < a`); proofs and `decreasing` bodies always have it. Nor in a `decreasing` definition where the elaborated branches use `h` though the source doesn't (a recursive call's proof reads it): there the bare `if`'s proof would give the definition a `%plain` form and another `unfold`, so another hash and other goals. Not an `if` in a match guard | `h: ` dropped (the hint underlines just `h:`, also on an `if` line), and each listed `h` from its `arithmetic [...]` (an emptied list becomes `arithmetic`); proofs change, so `--fix=if-name-unused` applies it by name only, after the trial (`examples/accept/lint-if-name-arithmetic.sw`) |
| `arithmetic-redundant` | `L-ARITHMETIC-REDUNDANT` | hint | an item of `arithmetic [h, ...]` that is a plain name in scope (a parameter, a `let`, an `if` condition, a match equation) or a proof field of one that is a record holding data (`weight.ok`; not `both.left` of a proof, nor a function written with a dot, `e.read`) whose fact `arithmetic` reads from scope anyway: the checker retries the tactic without the plain names (all together, else one by one when there are at most three) and flags those it still proves without. Not any other expression or an applied lemma (`h n`), and quiet on an `if h:` name that `if-name-unused` flags, whose fix drops it | the items dropped, an emptied list becoming `arithmetic`; proofs change, not statements (`examples/accept/lint-arithmetic-redundant.sw`) |
| `bool-false-prop` | `L-BOOL-FALSE-PROP` | hint | `False` or `True` written where a proposition is expected in a theorem's statement (its result, a hypothesis's type, a side of `→`, `↔`, `∧`, `∨`): the checker reads the `Bool` as `False = True`, not the empty proposition `Void` (or the trivial `Unit`). Not a side of an `=`, a `Bool` position, nor a definition (a `Prop`-valued definition's `True`/`False` arms are an idiom its proofs compute through) | `Void` for `False`, `Unit` for `True`; the statement's term changes, so it applies only when asked for by name, and the CLI leaves a theorem's statement to the editor (`examples/accept/lint-bool-false-prop.sw`) |
| `sum-by` | `L-SUM-BY` | hint | `xs.map f \|> .sum`, `(xs.map f).sum` or `xs \|> .map f \|> .sum`, with `map` and `sum` the library's, on a `List`, a `NonEmptyList` or a `Vec Nat`; not a `Set`'s (`set.map f` collapses duplicates, so its sum differs from `set.sumBy f`), nor a user's own `map` or `sum`, nor a mapped list that is named | `xs.sumBy f`, one pass with no intermediate list; *proved equal* by `List.sumMap` (`examples/accept/lint-sum-by.sw`) |
| `product-by` | `L-PRODUCT-BY` | hint | `xs.map f \|> .product`, `(xs.map f).product` or `xs \|> .map f \|> .product`, with `map` and `product` the library's, on a `List` or a `NonEmptyList`; not a user's own `map` or `product`, nor a mapped list that is named | `xs.productBy f`, one pass with no intermediate list; *proved equal* by `List.productMap` |
| `flat-map` | `L-FLAT-MAP` | hint | `xs.map f \|> .concat`, `(xs.map f).concat` or `xs \|> .map f \|> .concat`, with `map` and `concat` the library's, on a `List` or a `NonEmptyList`; not a user's own `map` or `concat`, nor a mapped list that is named | `xs.flatMap f`, one pass with no intermediate list of lists; *proved equal* by `List.flatMapEqConcatMap` |
| `non-empty-method` | `L-NON-EMPTY-METHOD` | hint | `xs.toList.f …` (also `(xs.toList).f …`, `xs.toList \|> .f …`, `List.f xs.toList …` and the sections `(.toList.f …)` and `.toList.f`, whose fix writes `(.f …)` and `.f`) on a `NonEmptyList`, with both names the library's, for `f` one of `find`, `findMap`, `findIndex`, `indexOf`, `filter`, `filterMap`, `flatMap`, `partition`, `takeWhile`, `dropWhile`, `span`, `take`, `drop`, `splitAt`, `takeRight`, `dropRight`, `count`, `any`, `all`, `contains`, `get`, `getOr`, `length`, `foldLeft`, `foldRight`, `sum`, `product`, `sumBy`, `productBy`, `only`, `init`, `scanLeft`, `toSet`, `concat`, `startsWith`, `chunksOf`, `windows` (not `maximum`, `last`, `map`, `sort`, whose `NonEmptyList` forms return something else) | `xs.f …`; *proved equal* by `NonEmptyList.fToList` |
| `get-or` | `L-GET-OR` | hint | `m.get key \|> .getOrElse fallback`, `(m.get key).getOrElse fallback` or `Option.getOrElse (Map.get m key) fallback`, with `get` a `Map`'s and `getOrElse` the library's; not a `List`'s or `Array`'s `get`, nor a named option | `m.getOr key fallback`; *convertible*, as `Map.getOr` is defined as the first form (`examples/accept/lint-get-or.sw`) |
| `let-else` | `L-LET-ELSE` | hint | a two-arm `match` of one scrutinee that is a block's last line (a definition's body, the last line of a block after `let`s, or an arm's whole result), with no guards, whose first arm has a pattern some value doesn't match and a result that is itself a block (`let`s and lines) or another `match` (the rest), and whose second is `_ => x` with `x` on one line. Not a way out written `None`, `Err _` or another constructor, nor one that comes first: those are another `match`, not the one `let … else` writes (its hash differs), and they change the definition's generated equations (`f.eq.none` becomes `f.eq.alt2`) that proofs name; not a rest of one line, a `match` that is an argument or an `if`'s branch, or one in a theorem or an instance | `let p := e else x` with the rest one level out; the same term, with the same hash (`examples/accept/lint-let-else.sw`) |
| `memo-applied` | `L-MEMO-APPLIED` | hint | `Function.memoiseOn keys f x`, `Function.memoiseBelow n f x` or `Function.memoise f x` with every argument at once (or the last piped in), which builds the table on every call; not a bound, passed or partly applied memoised function, nor one in a theorem or `Prop` definition | none: bind `Function.memoiseOn keys f` once (a `let` outside the loop, or a top-level `def`) and call that (`examples/accept/lint-memo-applied.sw`) |
| `length-in-loop` | `L-LENGTH-IN-LOOP` | hint | `xs.length` or `List.length xs` (the library's) inside an argument of a recursive call that passes the parameter `xs` on changed, or of a `foldLeft` step's accumulator: the whole list is walked at every step, so the loop is quadratic. Not a length taken once outside the loop or in a base case, of a parameter the recursion leaves as it is, nor in a theorem or `Prop` definition | none: carry the count down as a parameter (`examples/accept/lint-length-in-loop.sw`) |
| `decreasing-redundant` | `L-DECREASING-REDUNDANT` | hint | a recursive call's `[decreasing := proof]` in a `decreasing` definition where `auto` proves the same decrease from the guard or the facts in scope (its own search, bounded by its step budget, run once more on the call's goal; not if the goal has an unknown left, or the search runs out) | none: the proof `auto` finds is another term, so dropping the annotation changes the definition's hash (`examples/accept/lint-decreasing-redundant.sw`) |
| `allow-unused` | `L-ALLOW-UNUSED` | hint | an `@[allow "name"]` where that lint doesn't fire | none |
| `insert-new` | `L-INSERT-NEW` | hint | `if s.contains k then a else …` where the `else` arm inserts the same key (`s.insert k`, or `Set.insert s k`) into the library's `Set` and uses `s` only there; `s` is a name, a parameter of type `Set _` for the dotted form | `match s.insertNew k with \| None => a \| Some s => …`, each insert replaced by `s`; proved equal (`Set.insertNewNone`, `Set.insertNewSome`) |
| `conjunction-record` | `L-CONJUNCTION-RECORD` | hint | a theorem whose conclusion joins four or more facts with `∧`, and, in a theorem's proof, a take-apart three or more steps deep (`found.right.right.left`) | none: the record and its field names are the author's (docs/proving-guide.md, "Writing statements") |
| `named-arguments` | `L-NAMED-ARGUMENTS` | hint | a call of a definition passing two or more `Nat`, `Int` or `Bool` literals by position, in a program (not a theorem's proof); not a call of a helper whose body only builds a value from its parameters (`def at (row column: Nat): Position := { row, column }`), which is a shorthand for coordinates and the like | each such argument written `(name := e)` with the callee's parameter name; same term |
| `arrow-list` | `L-ARROW-LIST` | hint | a block that reads a `List` with `let p <- xs` ([`<-` on a list](#let-p---e-steps-through-option-and-result)), once for the whole block: its arrows in a row (with `let p := e` lines between them) as generators, `if c then … else []` around the last line as guards, a last line `[e]` as the result | none: the message shows `[for p in xs, q in ys, if c => e]`, or `=> ..e` for any other last line. The arrows are nested `List.flatMap`s and the comprehension ends in `List.map` or `List.filterMap`, equal by `List.mapIsFlatMap` but not convertible, so there is no fix |
| `comprehension` | `L-COMPREHENSION` | hint | a `flatMap` (`xs.flatMap f`, `List.flatMap xs f`, `xs \|> .flatMap f`) whose lambda's body is a `map`, `flatMap` or `filterMap` over a lambda, to any depth, in a form a [comprehension](#list-comprehensions) lowers to: `if c then Some e else None` as a guard `if c`, `if c then … else []` between generators, `match some \| p if c => e` as `some p in xs, if c`; a last `flatMap` (of two or more) over any other body as a spread result `=> ..body`, not a one-element list; not a single `map` or `filterMap` | `[for p in xs, q in ys, if c => e]`, each piece as written (`List.range a b` stays); same term, so every hash is kept. A nest that needs more than that (a `let` or a `filter` and `map` pair standing for a guard) is left alone. `--fix=comprehension` applies it (a hint is not fixed unasked) |
| `method-section` | `L-METHOD-SECTION` | hint | a lambda with one parameter `x` whose body starts with a dot chain on it, `x => x.f.g args` (the arguments, or the right operands of the operators `+ - * / % ++ == != < <= && \|\| in` and of `\|>`, may follow), where `x` is used nowhere else, and has no written type; not `x => f x` (eta), `x => x`, `x => 1 + x.f` or `x => x.f + x.g`; a comparison written `x.f > c` is stored turned round and is not found | `.f.g args`, bracketed where it has arguments or an operator and is an argument (`xs.map (.split ',')`, `xs.filter (.age < 18)`), unbracketed where it has none (`xs.map .name`); convertible: `x => x.f` is `.f`, which the elaborator makes the function `T.f` itself (see "The partial application" under Method sections). `--fix=method-section` applies it (a hint is not fixed unasked) |
| `compose` | `L-COMPOSE` | hint | a lambda with one parameter `x` whose body is two or more calls, one inside the last argument of the next, the innermost argument exactly `x`: `x => g (f x)`, and deeper `x => h (g (f x))`. `x` is used nowhere else and has no written type, and no function mentions it; not `x => f x` (eta), nor a lambda whose side is a method call on `x`, `x => inc (x.max 3)` (`method-section`'s), nor one whose `x`, result or a call's result is a proof (`Function.compose` is between types in `Type`), nor one with a dependent function, whose result type mentions its argument (`Function.compose` takes non-dependent functions) | `g ∘ f`, and `h ∘ g ∘ f`, the functions as written; *proved equal* in that it is applied only by name (`--fix=compose`): `Function.compose` is defined as that lambda, so the two terms are convertible, but the term and its hash change |
| `fold` | `L-FOLD` | hint | a definition (not a theorem, a `Prop`, a dependent result or a `decreasing` one, nor a member of a mutual group) over one `List` parameter by exactly two arms, `[]` and `[x, ..xs]` (in any column, or a body `match xs with`), with one recursive call: a left fold `\| [] => acc \| [x, ..xs] => f (step acc x) xs`, a tail call passing on every other parameter unchanged with the base the accumulator; or a right fold `\| [] => z \| [x, ..xs] => step x (f xs)`, the call on the tail with every other parameter unchanged, reached only through arguments, operators other than `&&`/`\|\|`, pairs and list items (not under an `if`, `match`, lambda or `let`), the result performing no abilities. Neither step may see `xs` otherwise | none: `xs.foldLeft acc step` and `xs.foldRight z step` (the message names `step` where the arm writes `step acc x` or `step x (f xs)`, else shows a lambda) are another term, so proofs using the definition's equations would need restating; `@[allow "fold"]` keeps one recursive for its proofs |
| `range` | `L-RANGE` | hint | a written `List.range a b`, and `List.range a (b + 1)`; not as the right side of `in` (`x in List.range a b` tests the list, where `x in a ..< b` is `List.inRange`, another term); not in the library, which no lint reads; a written `List.rangeFrom (b - a) a` too, in a definition's body (not a statement or proof): `List.range a b` unfolds to it, so its fix is convertible, not the same term; any other `List.rangeFrom count start` is not flagged (`start ..< start + count` is the same term for literal numbers only, and no fix could write it) | `a ..< b`, and `a ..= b` for an end written `b + 1`, an operand that binds more loosely than a range, and a range that is an operand of `++` or arithmetic, in brackets (see [Ranges](#ranges)); same term, so every hash is kept (for `List.rangeFrom (b - a) a`, a convertible fix: the edited declaration's hash moves) |
| `shadow` | `L-SHADOW` | hint | a lambda parameter, a `match` or pattern binder, a comprehension variable or a `let` that hides a local of the same definition (a parameter, a pattern variable, a lambda's or a `let`'s name), `let n := n + 1` included; not `_`, a constructor, the alternatives of an or-pattern (one binding), a top-level name (that is `W-LAMBDA-SHADOW`), a `match` arm whose pattern rebinds the variable being matched (`match k with | Succ k`, `| [x, ..xs]` on `xs`, `match seen.insertNew x with | Some seen`: a scrutinee that is a call counts as the local it starts from), position by position for several scrutinees, nor `rewrite … at h then`, which rebinds `h` by design (D3803, D3805), nor a `match induct` case binder named as a variable the call is passed (`match induct (count xs) with | eq2 x xs ih`: the case's `xs` is that argument as the case has it), nor, in a theorem's proof, a lambda parameter: it restates a program's function or a statement's variables, named as those are (D3815), while a `let` or pattern binder there still fires as does a lambda in a program, `Spec` definition or test | none: the new name is the author's; the message names the kind of binder it hides and a second label shows it |
| `nonempty-brackets` | `L-NONEMPTY-BRACKETS` | hint | `NonEmptyList.singleton x`, or the record `{ head = x, tail = [y, z] }` (a list literal as its tail, the fields in either order), where it is checked against a `NonEmptyList` already (an argument of a known type, a result type); not where nothing says so, since `[x]` there is a `List`; not a tail that isn't a list literal | `[x]`, or `[x, y, z]`, the parts as written; the record is the same term (a list literal there builds `{ head = x, tail = [y, z] }`), but `NonEmptyList.singleton x` is a call, so hashes move through declarations edited for it (`examples/accept/lint-nonempty-record.sw`) |
| `set-operator` | `L-SET-OPERATOR` | hint | `a.union b` or `Set.union a b`, and `a.intersect b` or `Set.intersect a b`, on sets, where the call is checked against a `Set` already (a result type, an argument of a known type); not a `Map`'s (it has no `∪`), nor a `List`'s, nor a user's own `union`, nor a call where nothing says a `Set` is expected | `a ∪ b`, `a ∩ b`, the operands as written, in brackets where they are not a name, call, field or literal, and the whole in brackets next to an operator; same term, so every hash is kept (`a ∪ b` on two sets is `Set.union a b`, D3931; `examples/accept/lint-set-operators.sw`) |
| `membership` | `L-MEMBERSHIP` | hint | in a statement, a body or a test: `List.Mem x xs` or `NonEmptyList.Mem x xs`; a set's, a map's, a bag's or a bimap's `s.contains x = True` (also `Set.contains s x`); a `Bool` test, a place the checker checked against `Bool` (an `if` condition, a `filter` predicate, an operand of `&&`, `\|\|` or `!`, a result), `s.contains x` on a set, a map, a bag or a bimap; each also under `!` or `¬`; not a `contains` with another argument, on a `Text` or a `NonEmptyList`, or a user's own; not a list's `xs.contains x = True` (below), nor `s.contains x = False`; not on a written range; not a `contains` where no `Bool` is expected; not one checked while the type of what it is called on, or the type expected, is still unknown (`both (t => y == 0 \|\| t.contains y) (_ => False) s`, where `t` is a set only once `s` is read: `x ∈ c` reads both types where it stands, so there it would be `List.Mem` or a proposition, another term) | `x ∈ s`, and `x ∉ s` under the negation, an operand that binds more loosely than `∈`, and the whole where a tighter operator is next to it, in brackets; same term, so every hash is kept: `x in c` elaborates to `List.Mem x c` (`NonEmptyList.Mem x c` on a non-empty list), `c.contains x = True` and, as a `Bool` on a set, a map, a bag or a bimap, `c.contains x` |
| `membership-list` | `L-MEMBERSHIP-LIST` | hint | `xs.contains x` (or `List.contains xs x`), and `!xs.contains x`, checked against `Bool`, on a list | `x ∈ xs`, `x ∉ xs`; convertible, not the same term: where a `Bool` is expected `x ∈ xs` is decided by `List.decMem`, whose test is `xs.contains x` (hashes move through the edited declarations). A list's `xs.contains x = True` in a statement is left alone: it is not `List.Mem x xs`, they are equal by `List.memContains`. Not reported in a theorem (its statement or its proof) or in a `calc`, `rewrite` or other proof form of a program, where the test restates a program's term and `x ∈ xs` would only be convertible with it |
| `guard-repeat` | `L-GUARD-REPEAT` | hint | an arm's guard that begins with `a = b` for two variables the arm's own patterns bind, `a` bound first, or `b = a` with `a` bound first: the pattern can write `a` twice instead ("A name written twice", `docs/guide/03-data.md`). In a match arm, a definition's arm and a clause lambda. A `b` the rest of the guard or the body uses is written `a` there too. Not a `==`, a named guard, an arm with repeats already, a name bound outside the arm or in an or-pattern, a punned field, nor a `b` used under an inner binder of `a`. Also an unguarded arm whose body is `if a == b then A else B` for two such names, `A` not using the later one (not `a == b && …`, nor a side bound outside, a field or a constant) | `b`'s binder written `a`, and `a = b` (with its `∧`, or the whole `if`) out of the guard; same term, except where `b` is renamed in its other uses or the guard was `b = a`: proved equal, applied with `--fix=guard-repeat`. The `if a == b` body has no fix: the repeated name is the type's `=`, not a `Bool` test, so the term would change |
| `or-fail` | `L-OR-FAIL` | hint | a `match` on an `Option` with `Some x => x` and `None => Fail.fail msg`, or on a `Result` with `Ok x => x` and `Err e => Fail.fail e` (the error itself: `Result.orFail` fails with it), the arms in either order, no guard, the library's `Fail.fail`. Not another value arm or failing arm, a `_` in place of `None` or `Err e`, `Err _ => Fail.fail msg`, nor several subjects; nor a definition's whole body, which keeps its equations | `o.orFail msg` (`r.orFail`), the subject piped where it is a call or a pipe (`xs \|> .nonEmpty \|> .orFail "…"`) and in brackets where it binds more loosely; convertible, not the same term: `Option.orFail o msg` is a call that unfolds to the `match`, so hashes move through the edited declarations. The trial may refuse it for a subject that calls a recursive library function in a `{Fail}` definition (it cannot yet walk those trees; the same limit as `option-map`'s there) |
| `unused-pattern` | `L-UNUSED-PATTERN` | hint | a name a pattern binds that nothing uses: in a match arm, an equation's arm, a lambda's pattern (`(a, b) => a`), a `let` pattern, a clause lambda, a comprehension generator, a handler clause's argument when it is taken apart, a record pattern (a punned `{ name }` too); "used" is any mention in the arm's guard or body, a dot call or a nested lambda included. Not a name starting with `_`, a constructor, a variable of an or-pattern (every alternative would have to change), an arm with an open goal `?` (the name is there for what fills it; `examples/goals/match-hypothesis.sw`), a plain parameter (`def f (n m: Nat) := n`: an instance's or an interface's method may ignore one, and `let`s are not this lint's), nor anything in a theorem's proof: there a name such as `[x, ..xs]` reads as the induction scheme even where the proof computes (D3657) | `_` where the name is (`name = _` for a punned record field); convertible, not the same term: a tuple pattern with a `_` in it compiles to a term without the unused projection, so hashes move through the edited declaration, and `--fix=unused-pattern` runs the trial first (a hint is not fixed by a plain `--fix`) |
| `bounded-forall` | `L-BOUNDED-FORALL` | hint | a `∀` or `∃` expression (after a theorem's colon, in a `def`'s type or a body; not a theorem's header binders) whose last binder is followed by its own membership: `∀ (x: T) => x ∈ c → P` and `∃ (x: T) => x ∈ c ∧ P`, the premise straight after the variable, written as an implication (a named premise `(h: x ∈ c)` is left alone, since its proof could be used) and `c` not mentioning `x`; the same on a bare name `∀ x => …`; not a binder written `(x ∈ c)` already | `(x ∈ c)` in the binder's place and the premise dropped; where the written `T` is not what `c`'s element type gives (an alias, say), `((x: T) ∈ c)` keeps it. Same term, so every hash is kept (the short form lowers to the long one, D3841). One fix for the binder next to the premise, the last of its `∀`, so `∀ (n: Nat) (x: Nat) => x ∈ xs → …` leaves `n` as written, and a `∀` run of bounded binders gets a fix each. A binder that ends a group, `(n x: T)`, is split off: `(n: T) (x ∈ c)`. `theorem t ∀ (x: T) (mem: x ∈ xs): P` is left alone: whether the header's premise should fold is D3844 |
| `subset` | `L-SUBSET` | hint | a written `∀ (x ∈ a) => x ∈ b`: a bounded binder whose body is the same variable's membership in another collection, the variable written nowhere else and both sides collections `∈` takes (a list, a non-empty list, a set, a map, a bag or a bimap); not a binder written with a type (`∀ (x: T) => x ∈ a → x ∈ b` is [`bounded-forall`](#lints)'s), and not a binder after another of the same `∀` (`∀ (n: Nat) (x ∈ a) => x ∈ b`), which the fix would have to keep | `a ⊆ b`, each side as written, in brackets where it binds more loosely; same term, so every hash is kept (`a ⊆ b` is `∀ (x ∈ a) => x ∈ b`, D3930), and goals print it that way too (`examples/accept/lint-subset.sw`) |
| `unused-ability` | `L-UNUSED-ABILITY` | hint, faded | an ability a function's written row names that its body never performs. It is the ability checker's own record of the body: each operation of an ability, each call whose row has it, each computation given as it is (`def wider: () → {Choose, State Nat} Nat := unbox box` passes on only what `box`'s function performs) and what a handler passes on, moved into the function's row. A callback's row counts once the call's row is solved from it (`xs.map f` with `f: Nat → {Fail} Nat` performs `Fail`, `xs.map (x => x + 1)` performs nothing), a lambda is a value whose body runs where something calls it, an attempt the checker undoes leaves nothing, and a computation whose row is still unknown where it moves into the function's row may perform any of its abilities. A lambda or handled computation in the body whose own row lists the same abilities as the function's counts as the function's (the record goes by the row's abilities). Not a row that ends in a variable (`{Fail \| e}` stands for the caller's abilities), `main`, an instance (the interface's field gives its type), an interface's method, or `Partial` (a mode, not an ability) | the ability dropped from the row, and the row's braces when it was the last one; proved equal (the row is the signature's, and a caller passing the function where a `{Fail}` one is expected is caught by the trial's "no new diagnostics"), so `--fix=unused-ability` applies it |
| `unused-import` | `L-UNUSED-IMPORT` | hint, faded | a name an `import` lists that no name lookup in the file reaches: not written on its own (`Set`), as a qualifier (`Set.empty`) or in a signature, and none of its constructors or operations written (`Some`, `get`). Uses are what the checker looked up while checking the file, so a lookup that lost to another meaning counts too. A doc link counts where it is resolved through the import; most resolve without one. A dot call (`xs.toSet`), a pipe section (`|> .size`) and an instance need no import, so a name used only that way is unused. Not `import N (..)`, a constructor imported on its own, a project namespace's `import` none of whose names is used (it makes the file depend on that namespace, whose instances and extensions come with it), a file with an error or an open goal, or an interface-only pass | the name taken out of the list with one comma, and the whole `import` line when it was the only name; same term. Only `--fix=unused-import` applies it (a hint), and the editor's fix-all on save leaves it out, since an import is often written before its first use |
| `arbitrary-fuel` | `L-ARBITRARY-FUEL` | hint | a `Nat` parameter used as fuel (matched as `Zero` or `Succ p` and passed on only as `p`, to the function itself, in the same place) that every call from the namespace's programs gives a number literal, or a constant whose body is one, where the `Zero` arm is an ordinary value (not one that fails or is `None` or an `Err`) and some counting arm can stop early, with an `if`, a `match` or a guard. The guessed cap silently answers wrongly for an input that needs more (docs/proposals/fuel.md §4.3): use `decreasing`, compute the fuel from the input, or give up explicitly. Not a `decreasing` definition, a fuel that is used otherwise, a recursion nothing stops early (`power 3 x` is `x * x * x`; the number is how many times, not a cap), calls in theorems and tests, nor a definition with a call that computes the fuel, passes the function as a value, calls it as a dot call or names the fuel; calls from another namespace aren't seen. `@[allow "arbitrary-fuel"] -- why` where the fuel is proved enough | none (it needs a human: a measure, a failing fallback or a proof) |
| `conditional-item` | `L-CONDITIONAL-ITEM` | hint | `..(if c then [x] else [])` as an item of a list literal, and `xs ++ (if c then [x] else [])`, where `xs` is not a list literal; not a conditional on the left (`(if …) ++ ys` elaborates its left side without the list type, so `[if c => x, ..ys]` is another term); not an `else` that isn't `[]`, a `then` of other than one item or a spread (`if c => ..xs` is not offered), an `if h: P` binder, nor a `++` next to a literal (`[a] ++ (if …)` is `append [a] …`, not `[a, ..…]`) | `if c => x` in the list: `[a, if c => x, b]`, `[..xs, if c => x]`; the same term, so every hash is kept (`[a, if c => x, b]` lowers to `[a, ..(if c then [x] else []), b]`, and `xs ++ (if …)` is the same `append xs …`; `examples/accept/lint-conditional-item.sw`), except where the `++` is the left side of another `++` (`(xs ++ (if …)) ++ ys`): the list literal there is elaborated without the list type, so that fix is convertible, and a proof that rewrites with the `++` form is refused by the trial (SW-6850) |
| `vec-brackets` | `L-VEC-BRACKETS` | hint | `VCons x xs`, `VNil` and `Vec.append u v`, and the patterns `VCons x xs` and `VNil`, where a `Vec` is already expected or matched (an argument of a known type, a result type, a scrutinee of a known type); not where nothing says so, since `[x]` there is a `List`, nor `VCons` used as a function, a receiver, or one that names its length `[n := k]` | `[x, ..xs]`, `[]`, `[..u, ..v]`, a chain `VCons a (VCons b VNil)` as `[a, b]`; the same term (`examples/accept/lint-vec-brackets.sw`) |

A lambda with a written parameter type (`(x: T) => …`) is left alone: the clause lambda has nowhere to write the type. Each fix writes the same term (every hash is kept; see [Clause lambdas](#clause-lambdas-match--match-some--and-matches-)), keeping the alternatives' text and layout.

- **Levels.** *warning*: shown by `check` (a `try:` line gives the fix) and in the editor's Problems; *hint*: shown in the editor (LSP severity Hint, with the fix as a `refactor.rewrite` action), the playground and by `stitchwort lint`, while `check` prints only how many there are; *error*: fails `check`; *off*: not reported. `check`'s exit status is otherwise unchanged by lints (D3786).
- **`stitchwort lint [TARGETS]`** checks as `check` does (files or namespaces, each with every namespace under it, sharing the check cache) and shows every lint at its level, ending `lints: 0 errors, 2 warnings, 1 hint`. It exits 1 when a lint at level warning or error fires.
  A namespace that doesn't exist is `E-NAMESPACE-UNKNOWN` (exit 1, with the nearest names), and a project file named by its path is `E-FILE-MODE` naming its namespace; neither ends with a hint count, but with `lints: not counted, the check stopped at the errors above`. A namespace named counts only its own lints and those of the namespaces under it: those of the namespaces they use are not shown, and the last line says how many there were (`lints: 0 errors, 0 warnings, 0 hints; 22 more lints in what they use, not shown`); lint those namespaces to see them.
- **`stitchwort lint --fix [TARGETS]`** applies the fixes of the lints at level warning or error whose class keeps the program's meaning, each first tried on the checked project with the promise its class makes (the trial `stitchwort rename` uses), then formats the declarations it touched and only those, each only if it was formatted before the fix (SW-6544: one that wasn't is left as the fix wrote it, and a `not formatted: FILE:LINE: `f` wasn't formatted before the fix` line says so, so the diff is the fix's alone), and the file's `import` lines when a fix changed them and they were formatted before (SW-6538: a name taken out of a multi-line `import Std (` list leaves the one-line form the formatter writes, and a removed `import` leaves no blank line pair); where the imports were not formatted before the fix they are left as the fix wrote them, and a `not formatted: FILE: its imports weren't formatted before the fix` line says so, so the diff is about the fix. With TARGETS (namespaces, each with those under it, or files), only the targets, the namespaces that use them and what those use are checked, so a namespace elsewhere that doesn't parse or has errors doesn't stop a fix (SW-5417); without, the whole project is. A bare `--fix` leaves hints alone, and when it found hints with fixes says so before its summary, with the lint names to give (`2 hints with fixes not fixed (a bare --fix leaves hints alone; name a lint to fix its hints): --fix=range (1), --fix=unused-pattern (1)`; `hints_not_fixed` in `--json`). **`--fix=NAME`** applies every fix of that one lint, at any level and of any class (`--fix=NAME,NAME` takes several, comma-separated or repeated: each round finds the fixes of all of them together and applies those that do not overlap, so the rest are found again in the next round, in the text as it then is; an unknown name is an error naming it, and a bare `--fix` can't be mixed with names; SW-6887). **`--dry-run`** prints the diff and writes nothing; **`--json`** prints the result (version 1: `applied`, `refused`, `skipped`, each with lint, class, file, line and declaration, and each file's diff). A fix inside a theorem's statement is applied only if it is same term (the trial proves every hash kept, so the statement means what it did: `membership`, `forall-arrow`) or `theorem-binders`; the others there are left to the editor. A fix is never applied in a file `lint: exclude:` lists. A fix its trial blames for a problem is refused, listed with why (a comparison that ran out of steps says so, rather than that the new term isn't convertible), and the rest are tried again, in rounds. **Each round's accepted fixes are written as soon as its trial keeps them** (SW-5200), with a progress line on stderr per round (`convertible fixes, round 2: trying 5 fixes in 3 files`, then `kept (1.4 s)` or `refused: 1 problems (6.4 s)`, and `wrote FILE` per file), so a run that is interrupted keeps its work: each round was checked on top of the ones before it, so the files on disk are always a state that checked. A problem no fix accounts for stops the run and exits 1, leaving what earlier rounds kept written; so does an error left in what was checked (SW-6507: a namespace with an error has no lints, so its fixes can't be found): each is printed on stderr as `check` prints it (SW-6527; `error: FILE:LINE: [CODE] message` in `--json`'s `errors`, and for a lone file), under a line saying fixes in a declaration that doesn't check weren't found (lints belong to each declaration that checks: a fix beside an unresolved `import` in the same file is still found, one in a declaration that uses the failed name or has its own error is not); `--dry-run` writes nothing. Lines in the report and `--json` are those of the file as it was before the run, whichever round found the fix (SW-5264). Each report line gives the fix's `file:line:column` (SW-6529; `column` in `--json`), so two fixes in one pattern are two distinct lines. The line is mapped back to the file as the run found it, but the column is the one the fix had in the text of the round that found it, so a fix on a line an earlier round rewrote may be a few columns off. A namespace target fixes what its files' paths do (SW-5217); a file of the standard library is refused without `--std`, and with it may be given as its path or its name relative to the library (`Set/Operators.sw`; SW-5405). The classes (docs/proposals/lint.md §3.2):
  - *same term*: another spelling of the same core term; every hash is kept. `--fix` applies it.
  - *same statement*: changes only proofs; every statement, and every definition's hash without proofs, is kept. `--fix` applies it.
  - *convertible*: a new term definitionally equal to the old; each edited declaration's type is kept and its old and new bodies are convertible (what `theorem _: old = new := byComputing` would check), and nothing new is reported. Hashes move through the edited declarations and what mentions them. `--fix` applies it, outside statements (a statement's wording is the author's, and a convertible fix may change what callers see).
  - *proved equal*: right by a std theorem, not by conversion; only "nothing new is reported" is checked, so a proof the edit breaks refuses it. Only `--fix=NAME` applies it.

  The clause-lambda lints, the rewrite lints, `named-arguments`, `comprehension`, `range`, `membership`, `bounded-forall`, `subset`, `guard-repeat` (its plain shape: see its row), `conditional-item`, `vec-brackets`, `generator-to-list`, `lambda-brackets`, `redundant-brackets` and `unused-import` are same term, `theorem-binders`, `rewrite-unneeded` and `arithmetic-redundant` same statement; `to-set`, `option-map`, `method-section`, `nonempty-brackets`, `membership-list`, `unused-pattern` and `or-fail` are convertible, `bool-compare`, `is-empty`, `insert-new`, `if-name-unused` and `compose` proved equal, as `unused-ability` is (it changes a signature, so the trial's promise is that nothing new is reported); `compose`'s two terms are convertible in fact, but its fix writes a different term, so it is asked for by name too. The trial compares a body with a `case` on a variable by walking the two case trees side by side, opening a leaf that calls a non-recursive definition (`Option.map`) or a `match` helper of the old body, so `option-map`'s fix is applied where they agree. A `match` the elaborator lifts to a helper (one on a call, or after an `if`) is compared by the helper's terms, old and new, never by its name, so a fix inside one is checked like any other. A `match` in an argument of a call or under a lambda (an `if`'s branches on a call, `go (match …)`) is compared where it stands, the call or lambda around it matched part by part with the new term's (SW-5279, SW-6549). It still refuses a convertible fix where a body has a `match` on a number literal, a `let` before the `match`, or a `match` under a lambda or call that the fix changes too (docs/proposals/lint.md §3.2).
- **`stitchwort lint --std [NAMESPACE…]`** lists the lints of the standard library's own files: `check --std` prints a named file's warning lints and counts its hints as `check FILE` does, but never lists the hint lints themselves, and programs don't see the library's lints (the library's warnings are pinned in `warning_pins.tsv`). Targets are library files or folders as for `check --std` (`Nat/Arith.sw`, `Nat`, `Std.Nat.Arith`, or a path on disk inside the library folder), each with everything under it; none names the whole library. The core's files are targets too (`core/Division.sw`, or `core` for all of them, as for `check --std`, which counts them: the core is checked as every session starts; the whole library includes them, SW-6440): they are named as their own files in the report (`std/core/Data.sw`), not as the joined `<prelude>`. The output has the form of `lint`'s (each lint with its message and fix, then `lints: 0 errors, 0 warnings, 31 hints in 13 library files`), plus a `code`, `file`, `count` table on stdout. The check cache is not used (a file it answers for has no lints to give), the files a target needs are loaded but only the named files' lints are listed. `--std-dir DIR` reads an edited copy of the library. `--json` prints the lints and every loaded declaration's hashes (version 1). **`--std --fix[=NAME]`** applies the fixes to the library's source (`--std-root DIR`, default `crates/elab/src/std` here or above): each round's edits are tried on a copy that a child process loads, and the declaration hashes are compared with the round before's, with the promise the fix's class makes, as `sweep theorem-binders --std` does. A *convertible* fix may move hashes, as in a project (SW-5348): for each declaration whose hash moved, one child process reading the library as the last kept round left it writes out the old terms, and one reading the edited copy asks the kernel whether each is convertible with the new declaration (a data type: the same terms outside proofs), so a declaration that is not, or whose conversion runs out of steps, refuses the fix; the two extra loads add a few seconds to a round that moves a hash. A *proved equal* fix, which may move hashes, is applied only when the whole library is the target. A fix in a core file is never tried: the core is checked before any trial, and its natives and pins are tied to its terms, so such a site is listed as skipped (`core: fix by hand`). `--dry-run` and `--json` are as for a project.
- **Configuration**, in `stitchwort.yaml`:

  ```yaml
  lint:
    levels:
      match-lambda: hint   # error | warning | hint | off
    exclude:
      - src/Generated.sw   # files no lint reports on, relative to the project folder
  ```

  An unknown lint or level is `E-PROJECT-CONFIG`, with the nearest name. Levels are applied when the diagnostics are reported, not when the code is checked, so changing them needs no re-check.
- **`@[allow "match-some"]`** before a `def`, an `export`, a `theorem` or an `instance` silences that lint on the declaration; several are `@[allow "a", allow "b"]`. An unknown name is `E-ATTRIBUTE`. A test takes no attributes.
- **In the editor**, each fixable lint offers its fix (a preferred `quickfix` for a warning, a `refactor.rewrite` for a hint) and "Allow `name` on `f`", which adds the `@[allow]` line. A same-term or same-statement fix is the edit itself; a convertible or proved-equal fix is a command, `stitchwort.lintFix`, which runs the trial first and applies the edit only if it finds nothing, else says what it found.
- **Fix all on save.** The server offers one `source.fixAll.stitchwort` action per file: every same-term fix in it, in one edit (a convertible, proved-equal or proof-changing fix is left to its own action or `stitchwort lint --fix`). In VS Code, `"editor.codeActionsOnSave": { "source.fixAll.stitchwort": "explicit" }` applies it on save; in the playground, text a lint calls unnecessary is faded and hints are underlined, not counted as errors or warnings.


Examples: `examples/accept/lint-match-some.sw`, `lint-match-lambda.sw`, `lint-matches.sw`, `lint-own-constructors.sw`, `lint-not-firing.sw`, `lint-allow-unused.sw`, `lint-to-set.sw`, `lint-option-map.sw`, `lint-bool-compare.sw`, `lint-is-empty.sw`, `lint-literal-division.sw`, `lint-literal-zero-divisor.sw`, `lint-numeral-wraps.sw`, `lint-nat-order.sw`, `lint-decreasing-redundant.sw`, `lint-arithmetic-redundant.sw` (and its `-not-firing` file), `lint-generator-to-list.sw`, `lint-lambda-brackets.sw`, `lint-redundant-brackets.sw` (and their `-not-firing` files), `lint-if-name-unused.sw`, `lint-if-name-arithmetic.sw`, `lint-if-name-not-firing.sw`, `lint-values-not-firing.sw`, `lint-insert-new.sw`, `lint-conjunction-record.sw`, `lint-named-arguments.sw`, `lint-guard-repeat.sw`, `lint-or-fail.sw` (and the last three's `-not-firing` files), `lint-comprehension.sw`, `lint-arrow-list.sw`, `lint-arrow-list-not-firing.sw`, `lint-method-section.sw`, `lint-compose.sw`, `lint-range.sw`, `lint-range-from.sw`, `lint-shadow.sw`, `lint-nonempty-brackets.sw`, `lint-membership.sw`, `lint-membership-non-empty.sw`, `lint-membership-list.sw`, `lint-bounded-forall.sw`, `lint-subset.sw`, `lint-unused-pattern.sw`, `lint-unused-ability.sw`, `lint-unused-import.sw`, `lint-arbitrary-fuel.sw` (and its `-not-firing` file), `lint-conditional-item.sw`, `lint-vec-brackets.sw` (and their `-not-firing` files), `lint-lowered-code-not-firing.sw` (every sugar that lowers to lambdas, quiet); `examples/projects/accept/lint-levels`, `examples/projects/reject/lint-level-error`, `config-unknown-lint`; `examples/reject/lint-allow-unknown.sw`, `lint-fold.sw`.

## New types

`type GuardId = new Nat` declares a type of its own around one value (docs/proposals/microtypes-2.md, D3828 to D3831; `examples/accept/new-type.sw`):

```
type GuardId = new Nat
type UserId = new Text
type Tagged (a: Type) = new a
type Seconds = new Nat with literals
type Metres = new Int with literals, arithmetic
```

- **It is a one-field record**, `{ value: Nat }`, whose one constructor is named as the type, where any other record's is `%mk`. So `GuardId 10` builds one, `ids.map GuardId` passes the constructor, `| GuardId n => …` and `let GuardId n := id` match one, and `id.value`, `{ value = 10 }`, `GuardId.ext` and record eta work as for any record. Where a type is written (a signature, a type's argument, anything checked against `Type`), `GuardId` is the type; anywhere else it is the constructor, with no `E-AMBIGUOUS` (which a data type `type Feet = | Feet (n: Nat)` still gets). `GuardId.GuardId` names the constructor anywhere. Type parameters are allowed; indices are not. A lowercase argument in a signature is bound as a type parameter, as for any type: `def Tagged.again (t: Tagged a): Tagged a` (`examples/accept/new-type-auto-bound-argument.sw`). The base type is one application: `new (List Nat)`, `new (Nat -> Nat)` in brackets. `new` is a word only right after `type T =` and before a type; elsewhere it is an ordinary name.
- **Distinct from its base and from every other type**: a `GuardId` where a `BadgeId` or a `Nat` is expected is `E-TYPE-MISMATCH`, and so is a `Nat` where a `GuardId` is. The notes say how to cross: a `Nat` variable `n` passed for a `GuardId` gets "wrap it, `GuardId n`", and a `GuardId` variable `id` passed for a `Nat` gets "take its value, `id.value`" (`examples/reject/new-type-base-variable.sw`, `new-type-value.sw`, `new-type-mixed-ids.sw`).
- **Literals are the constructor's** (D3829): a numeral or a text literal where a `GuardId` is expected is `E-TYPE-MISMATCH` with the note "write `GuardId 10`" (`new-type-numeral.sw`, `new-type-text-literal.sw`). `with literals` after the base opts in, as Lean's `OfNat` does: then a numeral (or `-k`, for a base that has negatives) or a text literal where the type is expected is the constructor applied to the literal checked at the base, `def timeout: Seconds := 30` being `Seconds 30`. A variable of the base type is never converted, either way. The opt-in is kept as the definition `T.%literals` beside the type, so a module that imports the type has it too. A decimal literal counts too, over `Float`. After `with`, only `literals` and `arithmetic`, each at most once, in either order and separated by a comma (`E-PARSE`, `new-type-with-what.sw`).
- **`with arithmetic`** (D3832; docs/proposals/microtypes-2.md §4 (b), stage 3; `examples/accept/new-type-arithmetic.sw`) makes a quantity, over `Nat`, `Int` or `Float` only (any other base is `E-TYPE-MISMATCH`, `new-type-arithmetic-text.sw`; so is a type with parameters). In an arithmetic expression or comparison with a value of such a type `T` over `B`, each part is a `T` or a plain `B`, not one type for all: `a + b`, `a - b` (the base's; on `Nat` it stops at zero) and `a % b` are `T`; `k * a`, `a * k` and `a / k` scale by a plain `B` and are `T`; `a / b` is a `B`; `-a` is a `T` (`Int`, `Float`). `a * b` is `E-TYPE-MISMATCH`, "`Metres` times `Metres` isn't `Metres`: multiply the numbers, `a.value * b.value`" (`new-type-arithmetic-product.sw`), and so is `k / a`. A literal is a `B` where it scales (`2 * a`, `a / 2`) and a `T` beside one (`a + 5`), which needs `with literals` (without, the note says to write `Metres 5`, `new-type-arithmetic-literal.sw`); a value of another type, `a + m`, is a mismatch as before (`new-type-arithmetic-mixed.sw`). Each operator is the base's on `.value`, wrapped where the result is a `T`: `a + b` is `Metres (a.value + b.value)`, so `byComputing` and `arithmetic` see through it (`(a + b).value = a.value + b.value`, `a + b = b + a`, `a < b → a + c < b + c`), and the JS is the base's arithmetic. Comparisons are the type's derived order, as without it. Over `Nat` and `Int` it also declares `T.%instAdd: Add T` (zero `T 0`, laws proved through `T.ext`), so `xs.sum`, `xs.sumBy f` and `Add.zero` work; `Float` has no `Add`. `Mul` is never declared. The opt-in is kept as `T.%arithmetic`, as `T.%literals` is.
- **Printing** (D3830): the derived `Show`'s `toText`, which `${…}` and `IO.print` use, is the value's own, `10` or `u1`; its `toSource`, which a list, an `Option`, another record and a test's failure use, is the constructor applied, `GuardId 10`, `UserId "u1"`. Goals and messages write a value as `GuardId 10` too.
- **Ranges** (D3833): `a ..< b` and `a ..= b` over a `new` type over `Nat` are lists of it (see [Ranges](#ranges)).
- **`==` and the order are the field's.** The derived `DecEq` decides `a = b` by the field's test, so `(a == b) = (a.value == b.value)` is `byComputing`. The derived `Ord` is `Ord.byKey T.value T.ext`, so `a < b` *is* `a.value < b.value` (and `<=` likewise) by unfolding: `theorem ∀ (a b: GuardId) (h: a < b): a.value < b.value := h` checks. `arithmetic` treats a `new` type over `Nat` or `Int` as its number, its order, its equations (`a = b` as `a.value = b.value`, in goals and facts) and `GuardId n` included ([`arithmetic`](#arithmetic)). A `Map GuardId V` is ordered as `Map Nat V` is. (A record declared with braces still gets the lexicographic derived order, whose `<` is `T.%compare a b = Less`, SW-5311. So does a `new` type in a standard library file, which has no generated `T.ext` to state the other with, SW-7679.)
- **At run time and at the JS boundary it is its field**: stored as the value (D866), and crossing as `js.unboxed` makes a record cross, `export type GuardId = bigint;`, `export type UserId = string;`, a `Map UserId V` as a plain object. A `new` type with type parameters, or over an `Option`, crosses as an object, as `js.unboxed` refuses those.
- **Formatting**: `stitchwort fmt` prints `type T = new B` and `… with literals, arithmetic` on one line; the self-hosted formatter (`tools/fmt`) refuses a file with one, as it does any `type` declaration outside its slices (D3831).

## Microtypes

A *microtype* is a type of its own around one value, so that ids of different kinds can't be mixed up. `type UserId = new Text` ([New types](#new-types)) is the short way to declare one; it is the record below with its constructor, printing and boundary form filled in. A one-field record is a different type from any other, with the same fields or not, and `@[js.unboxed]` makes it cross to JavaScript as the value itself (docs/proposals/microtypes.md):

```
import Std (Map, Option, Show, Text)

@[js.unboxed]
type UserId = { value: Text }

@[js.unboxed]
type OrderId = { value: Text }

instance UserId.instShow: Show UserId := Show.fromText (u => u.value)

export def ownerOf (orders: Map OrderId UserId) (o: OrderId): Option UserId := orders.get o
```

```ts
export type UserId = string;
export type OrderId = string;
export declare function ownerOf(orders: { readonly [k: OrderId]: UserId }, o: OrderId): UserId | undefined;
```

- **Inside Stitchwort it is a record.** Build one with `{ value = t }` (where its type is known), read it with `u.value`; passing an `OrderId` where a `UserId` is expected is `E-TYPE-MISMATCH`. `==`, `<` and `${…}` are derived as for any record; the derived `Show` prints `{ value = "u1" }`, so the one-line instance above makes `"${u}"` print `u1`. `UserId.ext` proves two equal from their `value`s. Converting a list is `ids.map (u => u.value)`: there is no `coerce` (D1069). At run time a record with one field is stored as that field (D866), so a microtype costs nothing.
- **At the boundary it is its field.** `js.unboxed` is allowed on a record without parameters that has exactly one field with a property (a proof field, like `valid: Email.isValid value = True`, doesn't count and is checked on the way in, as for any record). It crosses as the field's own JS form, both ways, everywhere a type can appear: a function's argument or result, a record's or a constructor's field, an `Option`, a list, a map's value. The old object form `{ value: "u1" }` is refused (`u: expected a string`).
- **In TypeScript it is a plain alias**, `export type UserId = string;` (or the field's type: `bigint`, `string[]`, …), used by name at every use (D1066). The alias doesn't keep `UserId` and `OrderId` apart in TypeScript; an app passes its plain strings straight in.
- **Map keys.** `Map UserId V` crosses as a plain object, `{ readonly [k: UserId]: V }`, when the record is `@[js.unboxed]` over `Text` and the map uses its derived order, which compares the field by `Text`'s and so sorts the keys as `Map Text V` does (D1068). A key's proof fields are checked. A microtype key in an order the program wrote (its own `Ord` instance, or `[ord := …]`) is `E-EXPORT`, as is a key that is a record without the attribute or a microtype over anything but `Text`.
- **Refused** (`E-ATTRIBUTE`): on a data type with constructors, a constructor or a field; on a record with type parameters, with no field with a property, or with two; on a record whose field is an `Option` (an `Option` of it couldn't tell `None` from `Some { value = None }`; an `Option` behind a synonym is `E-EXPORT` when an export reaches it); alongside `js.name` on its field; with an argument, or twice.

**The recipe**, as `examples/extract/microtype-orders.sw` does it:

1. *Declare.* `@[js.unboxed] type UserId = { value: Text }`, one per kind of id. Give it a one-line `Show` if `${u}` should print the text: `instance UserId.instShow: Show UserId := Show.fromText (u => u.value)` (the derived one prints `{ value = "u1" }`).
2. *Validate.* Put the rule in a proof field, `type Email = { value: Text, valid: Email.isValid value = True }`, so no invalid `Email` exists, and write the one way to make one from arbitrary text, a smart constructor:

   ```
   def Email.parse (t: Text): Option Email :=
     if h: Email.isValid t = True then Some { value = t, valid = h } else None
   ```

   Code that may fail says `{Fail}` instead and uses `Email.parse t |> .orFail "not an email address: ${t}"`. An export that returns `Option Email` gives JavaScript `string | undefined`; one that takes an `Email` refuses a string that fails the rule (`e: proof field `valid` ... doesn't hold`).
3. *Use as a `Map` key.* `Map OrderId UserId` needs nothing more: the derived order compares the field, so `Map.get`, `Map.insert` and the lemmas work as for `Text` keys. Keep the derived `Ord`; a key in another order can't cross (above).
4. *Export.* `export def ownerOf (owners: Map OrderId UserId) (o: OrderId): Option UserId`. In TypeScript the app passes `{ o1: "u1" }` and `"o1"`.

Examples: `examples/extract/microtypes.sw` (every position), `examples/extract/microtype-orders.sw` (the recipe).

## Interfaces

An interface describes what a type supports; an instance says how one type supports it; `auto` finds the instance by type (docs/proposals/interfaces.md, stages 1 to 5; `examples/accept/interfaces*.sw`, `examples/accept/eqeq-*.sw`, `examples/accept/operators.sw`).

```
-- A record of operations (and laws: proof fields), with a type parameter.
interface Pretty (a: Type) =
  { pretty: a -> Text }

-- An instance: a definition of the interface for one type, marked `instance`.
instance Item.instPretty: Pretty Item :=
  { pretty = i => "item" }

-- It may ask for instances of its type's variables.
instance Pretty.instList [auto p: Pretty a]: Pretty (List a) :=
  { pretty = xs => Text.join ',' (xs.map Pretty.pretty) }

-- Asking for one, by `auto`, named or not.
def shout [auto p: Pretty a] (x: a): Text := Pretty.pretty x ++ "!"
def whisper [auto Pretty a] (x: a): Text := Pretty.pretty x

-- A named alternative: a plain `def` of the interface's type, never found
-- by `auto`, passed by name.
def loud: Pretty Item := { pretty = i => "ITEM" }

test "by name" := shout [p := loud] MkItem == "ITEM!"
```

Only `auto` parameters are searched for instances. A plain implicit whose type is an interface, `[add: Add a]`, is solved by unification like any other, and if nothing in the call fixes it the error says so and suggests `[auto add: Add a]` (`examples/reject/implicit-interface-not-searched.sw`).

The library has these interfaces so far. `Ord` is a total order: `compare`, the relations `lessThan` and `lessEq` with their decisions `decLessThan` and `decLessEq`, and laws (`equal`, `flip`, `trans`, and four tying the relations to `compare`), with `DecEq` as its superclass `eq`. It has instances for `Nat` and `Int` (whose relations are `<` and `<=` themselves), `Float` (IEEE 754's total order, [Numbers](#float)), `Char`, `Text`, `Bool`, `Ordering`, lists and `Vec` (lexicographic), `Option` (`None` first) and pairs; `List.sort`, `List.maximum` and `List.minimum` use it (`List.sort [ord := descending] xs` for another order), and `Ord.fromCompare` (a comparison and its three laws) and `Ord.byKey` (a key that tells values apart; its `<` and `<=` are the key's own, so `c < x` on a `Fin` is `Fin.toNat c < Fin.toNat x`) build one. A declared data type or record gets one derived: constructors in the order they're declared, then the fields left to right, proof fields left out (`Dial` by its `position`), a list inside a nested type compared as lists are (`Packets [Number 1, Number 9] < Packets [Number 2]`), wherever it has `==` and its data fields have `Ord`, types defined together included (but not through a container whose `Ord` its module wrote, or in a group where one type has its own `Ord` or `DecEq`). Its `eq` is the type's `DecEq` instance, derived or the module's own; with its own, `Ord` is derived once that instance is checked, so a use of `<` on the type in what that instance itself needs has none. A module's own `instance T.instOrd: Ord T` replaces it (`examples/accept/derive-ord-*.sw`). `<` and `<=` are its relations, for every type ([Numbers](#numbers)). `Add` (`zero`, `add`, and the laws `zeroAdd`, `assoc`, `comm`: things you add in any order) and `Mul` (`one`, `mul`, and `oneMul`, `mulOne`, `assoc`: not commutative) are `+` and `*`, with instances for `Nat` and `Int`. `Sub` is `-`: it has `Add` as its parent (the field `add`), `sub`, and one law, `addSub: ∀ (x y: a) => sub (add x y) y = x`, which holds for `Nat`'s subtraction that stops at zero (`Nat.addSub`) as for `Int`'s (`Int.addSub`), so both are instances and generic code over `[auto sub: Sub a]` can add, subtract and cancel; a type whose subtraction breaks the law (a saturating counter, set difference) keeps a named function (`examples/accept/operators-sub.sw`, docs/proposals/subtraction.md). `Neg` is prefix `-`: it has `Sub` as its parent (the field `sub`), `neg`, and one law, `addNeg: ∀ (x: a) => add x (neg x) = zero`. `Int` is an instance (`Int.addNeg`); `Nat` isn't, having no negatives, and nor is `Float`, which has no `Add`. With `Sub`'s law it makes `x - y` equal to `x + -y` in every instance, so `sub` is its own field and never defined from `neg` (`examples/accept/operators-neg.sw`). The facts every instance shares are proved once, in std/Sub/Sub.sw: from `Sub`, `Sub.subSelf` (`x - x = 0`), `Sub.subZero`, `Sub.addZero`, `Sub.addSubLeft` (`(y + x) - y = x`), `Sub.addLeftComm` and `Sub.addCancel`; from `Neg`, `Neg.subEqAddNeg` (`x - y = x + -y`), `Neg.subAdd` (`(x - y) + y = x`), `Neg.addNegCancel`, `Neg.negOfAddEqZero`, `Neg.negNeg`, `Neg.negZero` and `Neg.negAdd`, so a new instance needs only its two laws (`examples/accept/mod-sub-neg.sw`). `List.sum`, `List.sumBy`, `List.product` and `List.productBy` use them, so `[(3: Int), -5, 1].sum` is `-1` and a list of a user's points adds up with its `Add` instance. `CommutativeRing` (`import Std (CommutativeRing)`, D3953) has two parents, `Neg` and `Mul`, and adds that multiplying commutes and distributes over adding (`mulComm`, `mulAdd`), how the type writes a whole number (`ofNat`, with `ofNatZero` and `ofNatSucc`) and its power function (`pow`, with `powZero` and `powSucc`); `Int`, `Mod n` and `Rat` are instances, and [`algebra`](#algebra) works at every instance. A numeral where an instance's type is expected is its `ofNat` ([Ring literals](#ring-literals)), so generic code writes `2 * x`. Its namespace has the facts every commutative ring shares, proved once from the laws: `CommutativeRing.addZero`, `addLeftComm`, `addNegCancel`, `addRightCancel`, `negOfAddEqZero`, `negNeg`, `negZero`, `negAdd`, `subEq`, `addMul`, `mulZero`, `zeroMul`, `mulNeg`, `negMul`, `mulLeftComm`, `mulMulSwap`, `ofNatOne`, `ofNatAdd` and `ofNatMul`. `Field` (`import Std (Field)`, std/Ring/Field.sw, SW-6258) has two parents, `CommutativeRing` (the field `ring`) and `DecEq` (`decEq`, so generic code can test a coefficient with `if nonzero: c ≠ Add.zero`), and adds the reciprocal `inv: k → k`, total, with the laws `invZero` (`inv Add.zero = Add.zero`, as `Rat.inv` does), `mulInv` (`x * inv x = Mul.one` for `x ≠ Add.zero`) and `zeroNeOne`. `Rat` is an instance (`Rat.instField`); there is no `/` in the interface, since `/` isn't an interface's operator: write `x * Field.inv y`. `algebra` works in a field as in any commutative ring, with `Field.inv x` an atom (`algebra [d * Field.mulInv c nonzero]`). The generic lemmas are `Field.invMul`, `invNonzero`, `mulEqZero` (a product is 0 only when a factor is), `invInv` and `mulRightCancel` (`a * p = b * p → a = b` for `p ≠ Add.zero`, the pivot step of elimination) (`examples/accept/field.sw`). `VectorSpace (d k: Type) [auto field: Field k]` (`import Std (VectorSpace)`, std/Ring/VectorSpace.sw, SW-6261) is vectors `d` over the field `k`: the field is an `auto` parameter (above), `neg: Neg d` a superclass giving `+`, `-` and prefix `-` on vectors, `scale: k → d → d`, and the laws `scaleOne`, `scaleMul`, `scaleAdd` and `addScale`. The vector type decides its scalars, so `VectorSpace.scale 2 place` knows `2` is a `Rat`. A field is a space over itself by `VectorSpace.ofField`, a function rather than an instance for every type at once (D4010), and `Rat.instVectorSpace: VectorSpace Rat Rat := VectorSpace.ofField` is the instance for `Rat`. `Mod p` is a field when `p` is prime, but not as an instance (an instance can't ask for a proof): `Mod.field (prime: Nat.Prime p): Field (Mod p)` (std/Mod/Field.sw, SW-6295; reciprocal `Mod.invOrZero`, 0 for 0) is passed by name, `Linear.solve [field := Mod.field prime]`, and `VectorSpace.ofField [field := Mod.field prime]` is the space (`Nat.primeOfIsPrime 7 byComputing` proves `Nat.Prime 7`). The generic lemmas are `VectorSpace.scaleZeroLeft` (`scale 0 x = 0`), `scaleZeroRight` (`scale p 0 = 0`) and `negScale` (`scale (-1) x = -x`). `Iso a b` (`import Std (Iso)`, std/Iso/Iso.sw, SW-6266) is a way across and back that lose nothing (`to`, `from`, `fromTo`, `toFrom`; `Iso.refl`, `Iso.flipped`, `Iso.then`), and `Add.transport`, `Sub.transport`, `Neg.transport` and (in std/Ring/VectorSpace.sw) `VectorSpace.transport` build an instance on `a` from one on `b` along it, so a record that is a pair renamed gets `+`, `-`, `-x` and `scale` from one `VectorSpace` line, which supplies the rest (Superclasses, below; `examples/accept/iso-transport.sw`; the round trips of a record and its pair are `byComputing`). `Union` and `Intersect` (`import Std (Union, Intersect)`, D3931) are `∪` and `∩`: `Union` has `union` and the laws `unionAssoc`, `unionComm` and `unionSelf`; `Intersect` has `Union` as its parent (the field `union`), `intersect`, `intersectAssoc`, `intersectComm` and the absorption laws `unionAbsorbs` (`a ∪ (a ∩ b) = a`) and `intersectAbsorbs` (`a ∩ (a ∪ b) = a`). `Set` is an instance of both; `Map` and `List` aren't, since their joins don't commute ([Logic notation](#logic-notation-in--and-exists), `examples/accept/set-operators.sw`). `DecEq` (`decide: (x: a) -> (y: a) -> Decidable (x = y)`) is the one `==`, `!=`, `if h: x = y` and `auto` use to decide equations, with `DecEq.uniqueEq` (any two proofs of an equation in a type with `DecEq` are equal) and `DecEq.sound`. `DecEq.byKey key inj` builds one from a key that tells values apart (`inj: ∀ (x y: a) => key x = key y → x = y`, the proof `Ord.byKey` takes), and its test is the key's own, so `(a == b) = (key a == key b)` is `byComputing` (`examples/accept/deceq-by-key.sw`). Decision procedures for anything else are instances too, but of `Decidable …` (`instance decToken: Decidable Token := …`): none of the rules below apply to them, and `auto` keeps its search for them (first fit, above the use). `Decidable p` is a record of a test and its proofs, `{ holds: Bool, sound: holds = True → p, complete: p → holds = True }` (SW-2746). Write one test first, `{ holds = Nat.equal m n, sound = …, complete = … }`, so that `==` computes to the test (on `Nat`, `a == b` is `Nat.equal a b`), or from a proof with `Decidable.yes proof` and `Decidable.no refutation`. `d.sound byComputing` proves `p` when `d`'s test computes to `True`, which is the proof `auto` writes; `Decidable.refute d e` turns `e: d.holds = False` into `¬p`. A proof splits on a decision by matching on its test, `match h: d.holds with | True => … | False => …`, or on the record, `| { holds = True, sound = s, complete = _ } => … s byComputing …`.

`Show` is the fifth: `toText` (what `${e}` inserts) and `toSource` (a source-like form, used for the elements of containers: text in quotes with escapes, `'a'` for a character; not promised to parse back). They agree except for `Text`, `Char` and `Float` (`3` and `3.0`, [Numbers](#float)). The library has instances for `Nat`, `Int`, `Float`, `Bool`, `Char`, `Text`, `Ordering`, lists, `Option`, tuples, `Vec`, `Fin`, `Map`, `Set`, `Bag`, `BiMap` and `Rat`; a declared data type or record gets one derived (`Dot`, `Rect 3 4`, `Node Leaf (-1) Leaf`, `{ name = "tea", price = 3 }`; proof fields left out), unless a field is a function, a type, or depends on an earlier field, or the type is nested in a container whose `Show` its module wrote, or is defined together with a type that has its own. Inside a nested type, lists and pairs print as their own instances print them: `Packets [Number 1, Packets []]`, and other containers as their derived `Show` does. A module's own `instance T.instShow: Show T` replaces it, and `Show.fromText f` builds one from a single function: `instance Point.instShow: Show Point := Show.fromText Point.toText`. A type with none is `E-INSTANCE-NONE` at the `${…}` (`examples/accept/show.sw`).

`Finite` is the sixth: `all`, a list of every value, and `complete`, the proof that every value is on it. The library has instances for `Bool`, `Ordering`, `Option`, pairs and `Fin n`; a declared data type or record that isn't recursive and whose fields are all finite gets one derived, its constructors in declaration order. `Finite.check` checks a `Bool` statement for every value by computing it ([`Finite` and `Finite.check`](#finite-and-finitecheck)).

**An enumeration's index** (D3856-D3858, [proposals/enum-index.md](proposals/enum-index.md); `examples/accept/enum-index.sw`). A declared data type whose constructors have no fields, without parameters and not defined together with other types, also gets `T.index: T → Nat` (its constructors numbered from 0 in declaration order, the order of the derived `<`), `T.count: Nat` and `T.fromIndex: Nat → Option T` (`None` from `count` on), and the lemmas `T.indexLt ∀ (c: T): c.index < T.count`, `T.fromIndexIndex ∀ (c: T): T.fromIndex c.index = Some c`, `T.indexFromIndex ∀ (i: Nat) (c: T) (h: T.fromIndex i = Some c): c.index = i`, `T.fromIndexBelow ∀ (i: Nat) (h: i < T.count): T.fromIndex i ≠ None`, `T.indexInjective ∀ (a b: T) (h: a.index = b.index): a = b`, `T.lessIndex ∀ (a b: T): a < b ↔ a.index < b.index` (when `<` is the derived one) and `T.allLength: (Finite.all: List T).length = T.count` (when `Finite` is the derived one). They're proved without the `cases` tactic, so there's no limit on the number of constructors. It also steps round its constructors (SW-5538; `examples/accept/enum-step.sw`): `c.after k` is the constructor `k` places on and `c.before k` the one `k` places back, `T.after: T → Nat → T` and `T.before: T → Nat → T`, wrapping round the end, total, with `k` any number. `T.afterIndex ∀ (c: T) (k: Nat): (c.after k).index = (c.index + k) % T.count` and `T.beforeIndex` (`(c.before k).index = (c.index + (T.count - k % T.count)) % T.count`) say where they land, and `T.afterCount` (`c.after T.count = c`), `T.afterZero`, `T.beforeZero`, `T.afterAfter` (`(c.after j).after k = c.after (j + k)`), `T.afterMod` (`c.after (k % T.count) = c.after k`), `T.beforeAfter` and `T.afterBefore` (`(c.after k).before k = c` and `(c.before k).after k = c`) are the laws, proved by the lemmas of `Nat/Cycle.sw`. A compass's turns are `c.after 1`, `c.before 1` and `c.after 2`. A module that declares any of these twenty-one names for the type keeps its own and gets none of them (`examples/reject/enum-index-own-name.sw`, `examples/reject/enum-step-own-name.sw`). The library's own enumerations don't get them yet: their lazy-loading index lists names from source, as for `T.ext`.

**`Mod n`** (`import Std (Mod)`; `examples/accept/mod-arith.sw`, docs/proposals/fin-arithmetic.md) is the numbers 0 to n - 1, where `+` and `*` wrap around, as on a clock: it has `Add` and `Mul` instances (with their laws proved for every `n`), a `CommutativeRing` instance (so `algebra` works on it), `DecEq`, `Ord` (by value) and `Show` (the number). `Fin n` stays the type of positions in a `Vec`, with no arithmetic, so that `i + 1` at the last position can't silently wrap; `Fin.toMod` and `Mod.toFin` convert. A value is `{ value: Nat, isLt: … }` and runs as a plain number. A numeral where a `Mod n` is expected is `Mod.ofNat k`, through its `CommutativeRing` instance ([Ring literals](#ring-literals)), so `(3: Mod 7)`, `x * 2 + 1` and `(-1: Mod 7)` (6) work; `Mod.ofNat` and `Mod.ofInt` make values from variables, and wrap (`(Mod.ofNat 150: Mod 100)` is 50, `(Mod.ofInt (-1): Mod 100)` is 99, by the Euclidean remainder); a numeral at or past a known `n` wraps the same way, with the hint `numeral-wraps`. `-` and prefix `-` wrap too, through `Sub` and `Neg` instances (`(Mod.ofNat 5: Mod 100) - Mod.ofNat 7` is 98, where `Nat`'s `5 - 7` is 0; `Mod.sub` and `Mod.neg` are the functions). `Mod.pow base exponent` is repeated squaring, about two multiplications per bit of the exponent. `Mod.inv i` is `Some j` with `i * j = 1` when `i` and `n` have no common factor (by `Nat.extendedGcd`, any `n`), else `None`: `Mod.inv (Mod.ofNat 2: Mod 17)` is `Some 9`. Moving by a `Nat`, `i.addNat k` and `i.subNat k` (which go through `Mod.ofInt`), has its laws: `addNatZero`, `subNatZero`, `addNatAddNat` (`(i.addNat j).addNat k = i.addNat (j + k)`), `subNatSubNat`, `addNatSubNat` and `subNatAddNat` (there and back is `i`); with `negZero`, `negNeg`, and the mirror laws `negSubNat` (`Mod.neg (i.subNat k) = (Mod.neg i).addNat k`) and `negAddNat`. `Mod.negOfInt` and `Mod.ofIntAdd` are the steps they are proved by. `Mod 0` has one value, 0, so that every `Mod n` has a zero. A dial: `turns.scanLeft (Mod.ofNat 50: Mod 100) (p t => p + Mod.ofInt t)`, a `NonEmptyList` of the positions (`List.scanLeft` returns one, the start first, so `.tail` is the positions after each turn and `.last` is where the dial ends up).

**`Rat`** (`import Std (Rat)`; std/Rat/Rat.sw) is exact rational numbers. A value is `{ num: Int, den: Nat, denPos: 0 < den, reduced: Nat.gcd num.natAbs den = 1 }`: lowest terms with the sign on the numerator, so each number has one form and `==` is equality of the fields (`Rat.ext`, `Rat.eqOfCross`: two `Rat`s whose cross products agree are equal). `Rat.fraction n d [auto positive: 0 < d]` normalises `n / d` by one gcd (`Rat.fraction 2 4` is `1/2`; `Rat.fractionCrossSelf`, `Rat.fractionOf` and `Rat.fractionCross` say what it computes); `Rat.ofInt`, `Rat.ofNat`, `Int.toRat`, `Nat.toRat`, `Rat.zero` and `Rat.one` make whole numbers. `+`, `-`, `*` and prefix `-` are the `Add`, `Sub`, `Mul` and `Neg` instances (`Rat.add`, `Rat.sub`, `Rat.mul`, `Rat.neg`, with the laws `zeroAdd`, `addComm`, `addAssoc`, `oneMul`, `mulOne`, `mulAssoc`, `addSub`, `addNeg`); `Rat.inv x` and `Rat.div x y` are total, as `Nat`'s and `Int`'s division is: `Rat.inv Rat.zero = Rat.zero` (`Rat.invZero`) and `x.div Rat.zero = Rat.zero` (`Rat.divZero`); `Rat.divChecked x y` is `None` when `y` is 0, else `Some (x.div y)`; lemmas that need a divisor not 0 take `x ≠ Rat.zero` as a hypothesis. `DecEq`, `Ord` (by value: `Rat.compare` compares `x.num * y.den` with `y.num * x.den`) and `Show` (`Rat.toText`: exact, never rounded; a decimal where the denominator has no prime factor but 2 and 5, `0.75`, `-0.5`, `0.125`, in full; `1/3` and `-1/3` otherwise; `5` for a whole number; D4005) are instances. `x.isInteger` and `x.toIntChecked` (`Some n` for a whole number) read whole numbers. The whole parts are `Int`s (std/Rat/Rounding.sw, SW-6229): `x.floor`, `x.ceil`, `x.trunc` (towards zero) and `x.round` (the nearest, a tie going up towards +infinity as `Float.round` does: `(2.5).round` is `3`, `(-2.5).round` is `-2`), with `x.abs` (a `Rat`) and `x.sign` (`-1`, `0` or `1`); the lemmas include `Rat.floorLe` and `Rat.ltFloorSucc` (`Rat.ofInt x.floor ≤ x < Rat.ofInt (x.floor + 1)`), `Rat.leCeil`, `Rat.ceilPredLt`, `Rat.absNonneg` and `Rat.absNeg`. `Rat.ofText` (std/Rat/Text.sw) reads `3/4`, `0.75`, `-2` and `-0.75` (one leading `-`, no `+`, no `.5`, `5.` or `1/0`, as `Text.toInt` is strict) and reads back `Rat.toText`; `x.toDecimalText places` writes exactly that many digits after the point, rounded as `round` is (`(1 / 3: Rat).toDecimalText 4` is `"0.3333"`). `Float.toRat x` (std/Rat/Convert.sw) is a double's exact value, `None` for the NaN and the infinities (`Float.toRat 0.1` is `Some 3602879701896397/36028797018963968`, not `1/10`), and `x.toFloat` is the nearest double, a tie going to the even one, as every `Float` operation rounds. Where a `Rat` is expected, numerals and decimals are `Rat`s, exactly, and `/` is `Rat.div` ([`Rat` literals](#rat-literals)): `(0.1 + 0.2: Rat) == 0.3`, `let half: Rat := 1 / 2`. `Rat.instCommutativeRing` (with `Rat.mulComm`, `Rat.mulAdd`, `Rat.ofNatSucc` and `Rat.pow`, repeated multiplication) makes `algebra` work at `Rat` (`examples/accept/rat-algebra.sw`). `Rat` is a [`Field`](#interfaces) instance (`Rat.instField`, in std/Ring/Field.sw); the laws the instance is built from are in std/Rat/Rat.sw (`Rat.invZero`, `Rat.invOfNonzero` and `Rat.mulInv`, `x * x.inv = Rat.one` for `x ≠ Rat.zero`), and std/Rat/Field.sw has the rest of its field laws as named lemmas: `invMul`, `invNonzero`, `invInv` (all x), `divEq` (`x.div y = x * y.inv`), `divMulCancel` (`a.div p * p = a`, the pivot step of elimination), `mulDivCancel`, `mulInvMul`, `mulMulInv`, `mulZero`, `zeroMul` and `mulEqZero`; whole numbers: `ofIntAdd`, `ofIntMul`, `ofIntNeg` and `ofIntSub`; order: `compareFraction` (comparing two fractions compares their cross products), `compareAdd` (`Rat.compare (x + z) (y + z) = Rat.compare x y`) and `compareMulPos` (the same for `* z` with `Rat.zero < z`).

**`Bag k`** (`import Std (Bag)`; `examples/accept/bag.sw`, docs/proposals/bag.md) is a multiset, items with how many of each, ordered by the items. A value is `{ counts: Map k Nat, positive: … }`, the map of counts and a proof (erased when the program runs) that every count in it is at least 1, so a count of 0 is never stored: taking the last `x` removes its entry, and two bags with the same count of every item are equal (`Bag.ext`). Build one with `xs.toBag` or `Bag.fromList xs` (also `Bag.empty`, `Bag.singleton x`); `bag.add x`, `bag.addCount x n` and `bag.take x` (one fewer, the same bag when there is no `x`) change it; `bag.count x` (0 when absent), `bag.contains x`, `bag.size` (all the items, repeats included, O(distinct)), `bag.isEmpty`, `bag.toList` (in order, each repeated), `bag.toSet` (the distinct items), `bag.entries` (`List (k, Nat)`: each distinct item once with its count, in item order) and `bag.mostCommon` (`Option k`: the largest count, the smallest item on a tie) and `bag.mostCommonAll` (`List k`: every item tied for the largest count, in item order) read it, and `bag.counts` gives the map. `==` compares the counts, `<` the maps of counts, and `${bag}` prints `Bag.fromList [1, 3, 3]`, all written in the library since the proof field stops them being derived. Lemmas: `countAdd`, `countAddOther`, `countAddCount`, `countAddCountOther`, `countTake` (`(bag.take x).count x = bag.count x - 1`, both cases), `countTakeOther`, `countFromList` (agrees with `List.count`), `memEntries` (`(x, n) ∈ bag.entries ↔ 0 < n ∧ bag.count x = n`), `entriesDistinct`, `entriesAscend`, `memEntriesItems` (the entries' items are `toSet`), `sumEntries` (`bag.entries.sumBy .snd = bag.size`), `takeAbsent`, `addTake`, `takeAdd`, `toListPerm` (`List.Perm xs.toBag.toList xs`), `sizeToList`, `sizeAdd`, `sizeFromList`, `sizeTake`, `sizeTakeLess` and `sizeTakeMostCommon` (for `decreasing bag.size`), `mostCommonPresent`, `mostCommonMax`, `mostCommonNone`, `memMostCommonAll` (`x ∈ bag.mostCommonAll ↔ 0 < bag.count x ∧ ∀ y, bag.count y <= bag.count x`), `mostCommonAllLower`, `mostCommonAllDistinct`, `mostCommonAllNil`, `mostCommonInAll`, and the reading `containsReads` (`bag.contains x = True` reads as `0 < bag.count x`). `x ∈ bag` is `bag.contains x = True`, as on a set or a map (`examples/accept/bag-membership.sw`). Two-bag operations are planned with these meanings (D3865): `addAll` adds counts, `union` takes the larger, `intersect` the smaller, `difference` subtracts down to 0.

**`BiMap k v`** (`import Std (BiMap)`, docs/proposals/bimap.md) is a one-to-one map, ordered by key and by value. A value is `{ forward: Map k v, backward: Map v k, agree: … }`, the two maps and a proof (erased when the program runs) that a key is bound to a value exactly when the value is bound back to the key; it is abstract (see "Abstract types"). `bimap.get key` and `bimap.keyOf value` look up each way in O(log n); `contains`, `containsValue`, `size`, `isEmpty`, `toList` (pairs in key order) and `toMap` (the forward map) read it; `inverse` swaps the maps in O(1); `remove key` takes the key and its value out (the same bimap when absent). `bimap.insertNew key value` is checked: `None` when the key or the value is bound already, even to each other (D3986); there is no replacing insert yet. `BiMap.fromList pairs` and `pairs.toBiMap` are `Option (BiMap k v)`, `None` on any repeated key or value, equal pairs included (D3988). `BiMap.empty` and `BiMap.singleton key value` build small ones; `==` compares the pairs and `${bimap}` prints `BiMap.fromList [(1, "a")]`. Lemmas: `getKeyOf` (`bimap.get key = Some value ↔ bimap.keyOf value = Some key`), `getInjective`, `keyOfInjective`, `ext`, `getEmpty`, `keyOfEmpty`, `containsReads`, `containsValueReads`, `getInverse`, `keyOfInverse`, `inverseInverse`, `memToList`, `sizeToList`, `sizeInverse`, `getToMap`; for `insertNew` `insertNewNone`, `insertNewFresh`, `getInsertNew`, `getInsertNewOther`, `keyOfInsertNew`, `keyOfInsertNewOther`, `sizeInsertNew`, `insertNewFreshBoth`; for `remove` `getRemove`, `getRemoveOther`, `keyOfRemove`, `removeAbsent`, `sizeRemove`; for `fromList` `fromListNone`, `getFromList`, `sizeFromList`, `toBiMapFromList`. `key ∈ bimap` is `bimap.contains key = True`, as on a set or a map, so `value ∈ bimap.inverse` is `bimap.containsValue value` (`examples/accept/bimap-membership.sw`).

**`Secret`** (`import Std (Secret)`, docs/proposals/service-words.md §3) is text that must not be shown: a password, a token, a signing key. It is an abstract type over `Text` (see "Abstract types"), so outside `Std.Secret` its text is read only by `secret.reveal`. `Secret.of text` makes one and `Secret.fromEnv name` (`{Env} Option Secret`) reads an environment variable straight into one. `${secret}` is `***`, alone or inside a record, an option or a list, so printing whatever holds one shows nothing. It has no `==`, no ordering and no `Json.Codec`, so a record holding one has no derived `==` (`E-INSTANCE-NONE`) and can't be marked `@[json]` (`E-MARK-FIELD`). Not covered: text that `reveal` gave prints as any text; a password typed as `Text` is not a secret; `secret.reveal == offered` is not a comparison in constant time, and none is in the library yet; memory is not wiped. `Secret.revealOf`: `(Secret.of text).reveal = text`. Guide: chapter 6, "A type that is never shown" (`docs/guide/examples/secret.sw`).

**`Stream a`** (`import Std (Stream)`; `examples/` in docs/guide, chapter 7; docs/proposals/streams-head-tail.md) is an infinite sequence: `Stream.iterate f x`, `Stream.unfold step start` (`step` gives a value and the next state), `Stream.repeat x`, `Stream.cycle xs` (a `NonEmptyList`'s elements in order, forever, in constant time per value; `(Stream.cycle xs).at n` is `xs.get (n % xs.length)`), `Stream.fromFn f`, `Stream.cons x s`, and `s.map f`, `s.zipWith t f`, `s.scan init f`, `s.drop n`, `Stream.interleave s t`. Read it with `s.head` and `s.tail` (a loop recursing on `s.tail` takes time in proportion to how far it reads), `s.at n` (the value at position `n`, which may take `n` steps), `s.take n` (a list), `s.find n p` (an `Option`), `s.fold n init f`, `s.findIndex n p` (the first position whose value satisfies `p`), `s.foldUntil n init f stop` (the accumulator and how many values it folded) and `s.findRepeat n` (needs an `Ord`; a `Stream.Repeat`, a record `{ value, first, again }` of the repeated value, the position it was first at and the position it came again, found in one walk with a `Map`). All of these read the stream's walk once, so a slow step runs once per value. Two streams with the same `at` are equal (`Stream.ext`); `Stream.bisim`, `Stream.bisimOn` and `Stream.unfoldUnique` prove equalities from `head` and `tail`. A law about `head` or `tail` of an unknown stream is proved by rewriting with `Stream.headIs` and `Stream.tailAt`, since they don't compute there. Only `Quot.sound` is assumed.

- **An interface is a record** (`type I (a: Type) = { … }`, [Records](#records)) that the compiler finds values of. Its parameters are types, then any `auto` parameters (below), and it is in `Type`; or it has one parameter that is a type constructor, below (`E-INTERFACE-SHAPE`). Its fields are its operations; a field whose type is a proposition is a law, erased at runtime.
- **Over a type constructor** (docs/proposals/lawful-monad.md §4.5, D3961, SW-6432; `examples/accept/interfaces-type-constructor.sw`). An interface's one parameter may be a type constructor, `interface Functor (f: Type → Type) = { map: [a b: Type] → f a → (a → b) → f b, … }`; its fields are then polymorphic, so it is in `Type 1` (written `: Type 1` or left out). An instance is for a type name with one argument left open, written as the name alone, `instance optionFunctor: Functor Option`, or as a lambda that says which argument is open, `instance resultFunctor: Functor (a => Result a e)`, the lambda's variable used once as one argument of the type and the others distinct variables. Instances are found, and overlap, by the type name, so `Result` has one `Functor`, over its value. A type's name alone is the constructor `a => Option a` wherever a type constructor is expected (`double [f := Option] (Some 4)`); given some of its arguments it isn't, `Result e` being `E-ARITY` with a note to write the lambda, since its last argument is the error (`examples/reject/type-constructor-partial.sw`). Superclasses work as for types (`functor: Functor f` in `Monad`). A head that isn't a type name with one argument open (`a => List (List a)`, `a => List Nat`) is `E-INSTANCE-HEAD` (`examples/reject/instance-head-type-constructor*.sw`); a goal whose lambda the type's instance doesn't fit (`Functor (a => Two a a)` against `Functor (a => Two a b)`) is `E-INSTANCE-NONE`, naming the instance (`examples/reject/instance-type-constructor-mismatch.sw`); a second parameter beside a type constructor is `E-INTERFACE-SHAPE`. The library's `Functor` (`map`, `mapId`, `mapMap`; std/Functor/Functor.sw) and `Monad` (`functor`, `pure`, `flatMap`, `pureFlatMap`, `flatMapPure`, `flatMapAssoc`, `mapIsFlatMap`; std/Monad/Monad.sw, SW-6433) are such interfaces, with instances `Option.instFunctor`, `Result.instFunctor` (over the value), `List.instFunctor` and the same three of `Monad`; their fields are the types' own `Option.map`, `List.flatMap` and so on. A generic call needn't name the constructor: an argument whose type is a type name, against `f t`, makes `f` the lambda of that type's instance of the interface the call asks of `f` (`Functor.map (Some 2) g`, `join (Some (Some 3))`; `Result Nat Text` makes it `a => Result a Text`, over the value, never the error; SW-6435, `examples/accept/interfaces-type-constructor-inferred.sw`). Nothing is guessed: if the type has no instance of one of those interfaces, or two of them leave different arguments open, the argument is `E-TYPE-MISMATCH` with a note saying which (`examples/reject/type-constructor-no-instance.sw`, `examples/reject/type-constructor-ambiguous.sw`), and `[f := …]` names it. Without such an interface asked of `f`, nothing changes. The callback may come first and the row be worked out alongside `f` (`examples/accept/interfaces-type-constructor-effects-inferred.sw`). A field may be effect-polymorphic, `map: [a b: Type] → [e: Effects] → f a → (a → {e} b) → {e} f b`, which `List.map` and `Option.map` fill as they are (`examples/accept/interfaces-type-constructor-effects.sw`).
- **Determined parameters** (docs/proposals/type-former-interfaces.md, SW-6037; `examples/accept/interfaces-determined.sw`). Parameters after the first are fixed by the instance found for the first: `interface Items (c: Type) (item: Type) = { items: c → List item }`, with `instance Items.instList: Items (List a) a` and `instance Stock.instItems: Items Stock (Text, Nat)`. Instances are found, and overlap, by the first argument alone, as for a one-parameter interface; the instance's later arguments may be any types built from its head's variables, and once it is chosen they are unified with the goal's. So in `def count [auto d: Items c item] (xs: c): Nat := (Items.items xs).length`, `item` is known from `d`, and `firstItem stock` has type `Option (Text, Nat)` because the instance for `Stock` says so. A goal whose later arguments differ from the ones its instance gives is `E-TYPE-MISMATCH`, naming the instance. Its superclasses are about the first parameter (below). An instance's later argument may also be fixed by one of its `auto` parameters, the instance for which gives it (multi-parameter-interfaces.md R3, SW-6054; `examples/accept/instance-determined-parameter.sw`): in `instance Items.instWrap [auto inner: Items c item]: Items (Wrap c) item`, `item` isn't in `Wrap c`, but the instance found for `Items c` fixes it, and in `instance Scaling.instPair [auto origin: Origin k] [auto first: Scaling a k] [auto second: Scaling b k]: Scaling (a, b) k` the instance for `a` fixes `k` and `origin`, and the one for `b` must agree (`E-TYPE-MISMATCH` if it doesn't, `examples/reject/instance-determined-disagree.sw`). Such a parameter must be a bare variable among the later arguments of an `auto` parameter's type that's about a head variable; it's an unknown the search fills in, never searched for itself, so an instance can't ask for an interface of it unless that, too, is fixed this way (`E-INSTANCE-CONTEXT`, `examples/reject/instance-determined-searched.sw`). A parameter nothing fixes is `E-INSTANCE-PARAMETER` (`examples/reject/instance-determined-unfixed.sw`).
- **`auto` parameters on interfaces** (docs/proposals/multi-parameter-interfaces.md R2, D4008; `examples/accept/interface-auto-parameter.sw`). After its type parameters an interface may take `auto` parameters, each an interface of one of them: `interface VectorSpace (d k: Type) [auto field: Field k] = { neg: Neg d, scale: k → d → d, … }`. As on a type (below), wherever the interface is written the dictionary is found, `VectorSpace d k` inside a function with `[auto field: Field k]` being the space over that `field`, and another is given by name, `VectorSpace Rat Rat [field := Rat.instField]`; in an instance's type it is found too, not written as a variable, and one given by name there must be the one the compiler finds (`E-INSTANCE-SUPER`, R4, `examples/reject/instance-dictionary-noncanonical.sw`), so that every way of reaching a `Field Rat` is the same. Inside the interface it is in scope, so the laws can use `Mul.mul` and `Add.add` on `k`. Each method takes it before the dictionary: `VectorSpace.scale: [d k: Type] → [auto field: Field k] → [auto vectorSpace: VectorSpace d k] → k → d → d`. For search it is one more determined argument: the instance found for `d` says which field. So generic code asks for both, `[auto field: Field k] [auto space: VectorSpace d k]`; without the first it is `E-INSTANCE-NONE` ("no `Field` instance for `k`") at the signature, with a note saying to add it (`examples/reject/vector-space-no-field.sw`). An `auto` parameter that isn't an interface is `E-DATA-AUTO` (`examples/reject/interface-auto-not-interface.sw`), and one about something other than a type parameter, or a type parameter after an `auto` one, `E-INTERFACE-SHAPE`. Two spaces written after one `[auto field: Field k]` share that field, which is why the field is a parameter and not a superclass.
- **Methods.** Each field `f` of `I` gives `I.f: [a: Type] -> [auto i: I a] -> …`, which takes the field from the dictionary it's given: `Pretty.pretty x`. `i` is the interface's name with a lower-case first letter (`pretty`, `decEq`), so `Pretty.pretty [pretty := loud] x` passes one by name. Methods are in the interface's namespace and can be imported: `import Pretty (pretty)`. On a dictionary `d`, `d.pretty` is its field, by dot notation.
- **Instances** are definitions marked `instance`, always named; `T.instI` or `I.instT` by convention (the name can't be in a namespace of the library: `Pretty.instNat`, not `Nat.instPretty`). The type must be the interface applied to a type name and distinct variables: `Pretty Nat`, `Pretty (List a)`, `Pretty (a, b)`, `Size (Vec a n)`, after unfolding synonyms (`E-INSTANCE-HEAD`: not `Pretty (List Nat)`, not `Pretty a`, not a non-interface). Its parameters may only be those variables (implicit, usually bound automatically), `auto` parameters asking for an interface of one of them, and, for an interface with several parameters, variables those `auto` parameters fix (above, "Determined parameters") (`E-INSTANCE-PARAMETER`, `E-INSTANCE-CONTEXT`). The body is any expression of the interface type.
- **One instance per interface and type name** (`E-INSTANCE-OVERLAP`), declared in the module that declares the interface or the type (`E-INSTANCE-ORPHAN`): in a project the namespace, in a single file the file. A synonym owns nothing: `type LocalNat = Nat` doesn't make its module an owner of `Nat`. Another choice for a type is a named alternative.
- **Finding one.** For `[auto i: I T]`: if unification already fixed it, that; otherwise the dictionaries in scope (parameters and `let`s of interface type, and the superclasses inside them), then the one instance for `T`'s type name, whose own `auto` parameters are found the same way. A dictionary in scope wins over the instance: inside `shout [p := loud]`, every `Pretty Item` is `loud`. Two different ones in scope is `E-INSTANCE-AMBIGUOUS` (pass one by name); none is `E-INSTANCE-NONE`. Nothing is guessed: while what's needed, or whether a dictionary in scope fits, depends on something not yet worked out, it waits until the rest of the declaration is, and is then `E-INSTANCE-UNKNOWN-TYPE` (annotate) or `E-INSTANCE-STUCK`. There's no depth limit, only a large step budget (`E-INSTANCE-BUDGET`, which means resolution stopped, not that there's no instance).
- **Superclasses.** A field whose type is another interface on the same parameter is a superclass: `interface Child (a: Type) = { base: Base a, law: … }`. In an interface with several parameters a superclass is about the first, the one instances are found by (`neg: Neg d` in `VectorSpace d k`); one about a later parameter is `E-INTERFACE-SHAPE`, whose note shows it asked for as an `auto` parameter instead (multi-parameter-interfaces.md R1, `examples/reject/interface-determined-super.sw`). The superclasses can't form a cycle (`E-INTERFACE-CYCLE`). A literal of an interface type may leave a superclass out: it's found like an `auto` argument, before the later fields are checked (so `law`'s type can compute with it). A dictionary in scope gives its superclasses too (`[auto c: Child a]` gives a `Base a`, `c.base`). An instance's superclass must be the instance the compiler finds for it (`E-INSTANCE-SUPER`). A superclass whose type has no instance of it at all is supplied by the instance (docs/proposals/iso-transport.md §3b, D4017; `examples/accept/supplied-parents.sw`): `instance Place.instVectorSpace: VectorSpace Place Rat := VectorSpace.transport Place.iso` alone gives `Place` its `Neg`, `Sub` and `Add` (`Place.instVectorSpace.neg`, `.neg.sub` and `.neg.sub.add`), so `+`, `-` and prefix `-` work with no line of their own. It's registered once the instance is checked, so the instance's own literal can't leave that superclass out (`E-INSTANCE-NONE`, `examples/reject/supplied-parent-own-body.sw`), and only in a module that may declare it (one owning the superclass's interface or the type). An instance declared for the superclass, written or derived, comes first and the child must agree with it (`E-INSTANCE-SUPER`, `examples/reject/supplied-parent-differs.sw`); two instances that would supply the same superclass are `E-INSTANCE-OVERLAP`, naming both (`examples/reject/supplied-parent-twice.sw`): declare it once. Messages name a supplied instance by its supplier and path (`Place.instVectorSpace.neg.sub`), and its definition is `Place.instVectorSpace.%instSub`. Asking for an interface and its own superclass on one type is `E-INSTANCE-REDUNDANT`.
- **Order.** As elsewhere, declarations can be in any order: the rest of the module is checked after its instances, and an instance after the instances of its superclasses and of the interfaces it mentions, and after those that the functions it uses ask for at a type it names (`{ send = Json.encodeText }` for a `Crate` waits for `Crate`'s `Json.Codec`), directly or through definitions of the module. An instance needed where it can't be checked first (it depends on the declaration that needs it) is `E-INSTANCE-NONE`, with a note saying so.
- **`auto` parameters on types.** A data type, record or synonym may have `auto` parameters among its parameters, always named: `type Map (k: Type) (v: Type) [auto ord: Ordered k] = { … }` (docs/proposals/interfaces.md §7.5; `examples/accept/data-auto.sw`). Wherever the type is written, the parameter is found as a function's `auto` argument is: `Map Text Nat` is `Map Text Nat [ord := Ordered.instText]`, and inside a function with `[auto ord: Ordered k]`, `Map k v` is the map with that `ord`. Another one is given by name, in its place: `Map Nat Nat [ord := descending]`. Printed types (hovers, hints, goals, messages) leave the argument out when it is the instance search would find (`Map Text Nat`), and show it when it is another (`Map Nat Nat [ord := descending]`) or a variable (`[ord := o]`). The dictionary is part of the type, so maps built with different ones have different types (`E-TYPE-MISMATCH`, with a note); an operation on an existing map takes the ordering from the map's type, whatever else is in scope. A variable for it, `(m: Map k v [ord := o])`, is bound automatically like a type variable, and covers maps with any ordering. In an instance's type it must be written that way, `instance Map.instPretty: Pretty (Map k v [ord := o])` (`E-INSTANCE-HEAD` otherwise): where the instance is used, `o` is the one in the type, not found again. It must ask for an interface (`E-DATA-AUTO`), and types defined together must have the same `auto` parameters. The kernel sees an ordinary parameter, and the value has no field for it.
- `[auto` followed by an uppercase name in a type is a binder: `[auto Pretty a] -> Text`. A list literal starting with a variable called `auto` applied to a constructor would need brackets.

## Abilities

```
-- An ability and its operations. Each operation takes one argument and
-- performs only its own ability. Its parameters are written in rows:
-- `{State Nat}`, and `{Parse Char}` for `Std.Parse`'s parsers of text.
ability State (s: Type) where
  get: () -> {State s} s
  put: s -> {State s} ()

-- A function type may list the abilities calling it performs, and a row
-- variable `e` (bound automatically, like a type variable) for "whatever
-- else". `{e}` alone is just the variable (an effect-row parameter: code
-- abstract over it can't construct, inspect or branch on it). `A -> B` is pure
-- and total.
def tick(): {State Nat} Nat :=
  let n := get()
  put (n + 1)
  n

-- A handler removes one ability. Clauses run outside the handler: `k`
-- resumes the computation (with the handler still in place) and may be
-- called any number of times. A `return` clause and a clause for every
-- operation are required.
def allResults (prog: () -> {Choose | e} a): {e} List a :=
  handle prog() with
    | return x       => [x]
    | choose u, k    => List.append (k True) (k False)
```

Effectful code is written in direct style. Arguments are evaluated left to right, named ones where they are written ([Named arguments](#named-arguments)), and the lines of a block in order, as are the parts of a sequence `(a; b)`, which are block lines on one line ([Layout](#layout)). The left side of `|>` runs before its right, so `Mul (text "mul("; nat()) (char ','; nat()) |> Parse.before ")"` reads the `)` last. An argument that performs runs before the call, whether or not the function uses it: `saving.toNat |> .fold (Fail.fail usage) (least => least)` fails even when `toNat` finds a number, since `Fail.fail usage` is an argument. A default that performs belongs in a `match`, or in `Fail.need saving.toNat usage`, or behind `() =>` where the function takes one (`Parse.valueOr found (() => …)`). A handler's clauses on their own lines must line up: a `|` at another column belongs to an enclosing handler. An operation on its own (`choose`) is a function, `x => choose x`. A dot call to an effectful function is a call like any other and runs where it's written, also with no further arguments and at the end of a chain of pure calls (`1 + w.toNat.orAbort`). A signature can be a computation that isn't a function: `current: {State Nat} Nat`. Naming or calling a computation where a plain value is expected runs it there, so it's allowed only if it may perform nothing: a function over any row `{e}` used at the empty row, or a `Std.Effect.Comp NoOp NoRes a`, gives its `a` ([proposals/let.md](proposals/let.md) §8). Where a computation is expected (a parameter, constructor field, list item or tuple part of type `Std.Effect.Comp …`), a computation is passed as it is and not run: `isDone c` sees `c` itself, and `Effect.runPure (Done 3)` is `3` ([proposals/effect-polymorphism.md](proposals/effect-polymorphism.md), stage 0). Such an argument is a computation in the parameter's row, not the caller's: one that performs an ability the parameter's row lacks is `E-ABILITY`, which says what the parameter takes, even where the caller may perform it (`examples/reject/passed-computation-ability.sw`). The types stay different: a function returning a computation isn't a function returning a value. So a handler's continuation is kept as a function (in a constructor field, a list, a `State`) by a function that calls it, `Waiting grams (answer => resume answer)`, not as `resume` itself: that is `E-TYPE-MISMATCH`, "`resume` returns a computation still to be run, not its result", with the function to write (`examples/accept/resume-kept-by-calling.sw`, `examples/reject/resume-kept-as-function.sw`). A row written `{}` is no row: `{} Nat` is `Nat`. A row is written only on a result type, after `->` or a definition's `:` (D1141): a parameter's type that starts with one, `(c: {} Nat)` or `(c: {IO} Nat)`, is `E-PARSE`, which says to leave out an empty row, or to take a function such as `() -> {IO} Nat` (`examples/reject/row-in-parameter-type.sw`). Messages print the empty-row computation type in full, `Comp NoOp NoRes Nat`, so it is not mistaken for `Nat` (except the mismatch above, which describes it in words). A pure function can use a handler inside; what it handles doesn't appear in its type. How this is translated into ordinary data is described in `docs/core.md`, under "Abilities".

`Effects` (`import Std.Effect (Effects)`) is the type of an effect-row parameter, so a data type can be parameterised by effects as it is by types, and the row goes inside the type's functions: `type Handlers (e: Effects): Type = | MkHandlers (onStep: Nat -> {Partial | e} Nat) (onDone: Nat -> {Partial | e} Nat)`, and `def drive: [e: Effects] -> Handlers e -> Nat -> {Partial | e} Nat`, where `{e}` and `{A | e}` stand for that row (`examples/accept/partial.sw`). Rows are abstract indices: a program can declare an `Effects` parameter and pass it on, but cannot build, compare or inspect one ([proposals/effect-polymorphism.md](proposals/effect-polymorphism.md) §7, D1142, D1143).

### `IO`

`IO` is an ability with `print: Text -> {IO} ()`, `readLine: () -> {IO} Option Text` and `readAll: () -> {IO} Text` (also `IO.print`, `IO.readLine`, `IO.readAll`). `IO.simulate lines prog` runs `prog` against scripted input and records what it prints; `IO.simulateWith seed lines prog` does the same with `IO.randomSeed` giving `seed` (0 under `IO.simulate`). `IO.args()` gives the program's arguments, those after `--` in `stitchwort run Main.main -- a b` or after a built executable's name (none under `IO.simulate`). The time and the environment are abilities of their own, handled into `IO` by `main`: `Clock.now ()` gives an `Instant` (`toSeconds`, `toMillis`, `toMicros`; `Instant.ofSeconds` and the like make one), `Clock.elapsed ()` a `Duration` that only goes forward (for time limits and timing) and `Clock.pause duration` waits, run by `Clock.real` in a program and by `Clock.fixed instant` or `Clock.ticking start stepMicros` in a test (where a pause takes no time and moves `elapsed` on); `Env.get name` gives an `Option Text` and `Env.getOr name fallback` a `Text`, run by `Env.real` or by `Env.fixed [(name, value), …]` (`docs/guide/examples/clock.sw`). Both real handlers take a program that also uses `IO`: `Clock.real (() => IO.print …)`. They are built on `IO.host (name, wire)`, the library's one way to the rest of the host, which carries a `Host.Wire` (`Absent`, `Number`, `Words`, `Items`, `Bytes`) and stops the run with `E-IO` for a name the runner doesn't have; programs use the wrappers. `Net` is the network's (`docs/guide/examples/net.sw`): `Net.listen (interface, port)`, `Net.accept listener`, `Net.receive (socket, limit)` (`Arrived bytes`, `Closed` or `TimedOut`; at most 64 KiB), `Net.send (socket, pieces, limit)`, `Net.finishSending socket` (no more will be sent; still receives), `Net.close socket` and `Net.stopListening listener`, with a `Duration` (`Duration.ofSeconds`, `ofMillis`, `ofMicros`) for each limit and a `Net.Error` for each failure; run by `Net.real` in a program (not under `--js` or in the playground; 1,024 handles open at most) and by `Net.scripted callers` or `Net.scriptedWith faults callers` in a test. `Net.stopCleanly (within := duration): {IO} ()` asks for a clean stop: from then on the first SIGTERM, SIGINT, SIGHUP or SIGQUIT doesn't end the program but makes every `Net.accept` answer `Err Stopping` (and ends a `Clock.pause`), and the program has `within` to return before it is ended as before; `Net.askedToStop (): {Net} Bool` says at once whether it has been asked, for a loop in the middle of a conversation; in a test, `Net.Faults`'s `stopAfter := Some n` asks as caller `n` connects, and under `Net.scriptedTimed` its `stopAt := Some duration` asks once the clock has run that long, in the middle of a caller if that is where it is (a `send` that the faults make `TooSlow` takes its limit on that clock).

- `IO.readLine()` gives the next line without its LF (and a CR just before it), `None` once nothing remains.
- `IO.readAll()` gives everything that remains, verbatim, line endings included; `""` once nothing remains. After it, `IO.readLine()` is `None`; after some `IO.readLine`s it gives the rest. Under `IO.simulate` it gives the remaining scripted lines, each followed by LF.
- `Text.lines: Text -> List Text` follows Rust's `str::lines`: split on LF, drop a CR right before an LF, and the last line's ending is optional. `"a\nb"` and `"a\nb\n"` both give `["a", "b"]`; `""` gives `[]`; `"\n"` gives `[""]`; `"a\r\nb"` gives `["a", "b"]`. A CR anywhere else stays, including a final one.
- `IO.readAllLines(): {IO} List Text` is `(readAll()).lines`. It is total.
- Four lower-level operations are what a terminal handler is built on ([proposals/terminal-io.md](proposals/terminal-io.md) §4): `console: () -> {IO} Console` says whether standard input and output are terminals, and the size (`Console` is `{ inputIsTerminal: Bool, outputIsTerminal: Bool, columns: Nat, rows: Nat }`, 0 by 0 when the size isn't known); `keysMode: Bool -> {IO} ()` enters or leaves keys mode (on a terminal: no line editing or echo, Ctrl-C still stops the program; the alternate screen, cursor hidden, no wrapping; put back however the program ends); `readBytes: () -> {IO} Option (List Nat)` gives the bytes of one read, `None` at the end; `write: Text -> {IO} ()` writes the text with no line ending, then flushes. `print`, `readLine` and `readAll` leave keys mode first. Without a terminal (pipes, the playground) `console` says so and keys mode changes nothing. Under `IO.simulate`, `console` says there's no terminal, `keysMode` does nothing, `readBytes` gives the remaining scripted lines as UTF-8 (`Char.utf8`), each followed by LF, in one read, and `write` records its text as a payload (`examples/accept/terminal-ops.sw`).

- `IO.printError: Text -> {IO} ()` writes the text and a line ending on standard error, after flushing standard output, so the two interleave as written on a terminal. `IO.simulate` and `Terminal.scriptedHost` drop it: it isn't the program's output.
- `main`'s row is `IO` with either of `Fail` and `Partial` added: `{IO}`, `{IO, Fail}`, `{IO, Fail, Partial}` (or a pure `() -> ()`), and its result is `()` or an `ExitStatus` (below). Anything else is `E-MAIN-TYPE`; another ability has to be handled inside `main`, the host's by their real handlers (`Files.onDisk`, `Clock.real`, `Env.real`), which leave `IO`. A `main` with `Files` in its row gets a note saying to wrap its body in `Files.onDisk`.

### `Args`

`Args` (a standard library namespace, SW-3381; [proposals/args.md](proposals/args.md)) describes a program's command line once and parses it as a pure function of a `List Text`. A spec, `Args.Spec a`, starts at `Args.Spec.start f` (`f` takes the options' values in order, its parameter types written) and takes one `.and` per option: `Args.flag name`, `Args.option name (default := d)`, `Args.required name`, `Args.optional name`, `Args.many name`, and `Args.arguments metavar (atLeast := n)` for the positionals (at most one). Each takes `help`, and each option `metavar` (what help calls its value; the type's own if omitted); the value's type needs an `Args.Value` instance (`Text`, `Nat`, `Int`, `Path`; `Args.choice` for a type with `Finite` and `Show`). The accepted forms are `--x`, `--x v`, `--x=v` (a value may start with `-`), `--` (the rest are positionals), a lone `-` (a positional) and `--help`/`-h`; a non-repeating option given twice is `Repeated`.

`Args.parse program spec arguments` gives `Args.Outcome a`: `Run a`, `Help text` or `Wrong error`. `Args.Error` is `Unknown name suggestion`, `NeedsValue name metavar`, `BadValue name value expected`, `TakesNoValue name value`, `Repeated name`, `Missing name` or `Unexpected argument`, and `error.describe` is its message. `Args.usage`, `Args.help` (wrapped to 80 columns) and `Args.complaint` (message, usage, "Run 'NAME --help' for more.") make the text. `Args.run program spec body` reads `IO.args()`: help to standard output (exit status 0), a mistake's complaint to standard error with exit status 2 (`Args.misuse`, the convention of Bash builtins, `argparse` and Go `flag`; [proposals/exit-status.md](proposals/exit-status.md)), otherwise `body options` (a `()` body gives status 0; `Fail` gives 1); `Args.runStatus` takes a body that returns an `ExitStatus`; `Args.runOn` and `Args.runStatusOn` take the list itself. `Args.problems spec` lists a spec's mistakes (a name used twice, two positional specs, `help`/`h`). The guide has an example ([chapter 11](guide/11-running-and-shipping.md#a-command-line)).

### `Files`

`Files` (`import Std (Files, Path, FileError)`, std/Files/Files.sw) is the ability for the disk, separate from `IO`: code whose row is only `{Files}` touches files and nothing else (it can't print), and its handler decides which files; `{IO}` promises nothing, being everything outside the program, the disk included, through `IO.host` ([proposals/file-io-and-text.md](proposals/file-io-and-text.md) §2, D3585, D3595). Its operations work on a whole file or one folder, and each returns a `Result`:

- `read: Path -> {Files} Result Text FileError`: the whole file, as UTF-8 (`NotText` if it isn't).
- `write: (Path, Text) -> {Files} Result () FileError`: replaces the file whole, or creates it, through a temporary file beside it renamed over it, so the file is never half written. An existing file must be writable (`NotPermitted` otherwise, whatever its folder allows) and keeps its permissions, though not its other hard links or its owner; the temporary file is never readable more widely than the file will be. Something that isn't a regular file (a device, a pipe) is written in place, and a link is written through, even to a file that doesn't exist yet. It never creates a folder: a missing one is `NotFound`.
- `list: Path -> {Files} Result (List Entry) FileError`: a folder's entries, `{ name: Text, kind: FileKind }`, sorted by name in `Text.compare`'s order (by scalar value), so every system gives the same order. One level; a name that isn't UTF-8 has each bad sequence replaced by U+FFFD.
- `info: Path -> {Files} Result FileInfo FileError`: `{ kind: FileKind, size: Nat }`, the size in bytes (0 for a folder). `FileKind` is `File | Folder | Other` (a device or socket, say).
- Symbolic links are followed. There's no remove, rename, making a folder, streaming or bytes yet.

`Path` is `{ parts: List Text, absolute: Bool }`. `Path.parse text` (also `text.toPath`) splits at `/`, dropping empty parts and `.`, keeping `..`; a leading `/` makes it absolute; `""` and `"."` are the starting folder. `path.normal` does the same to a path's parts (each split again at `/`, then `""` and `.` dropped), and it is how every operation, on the host and on the pretend disk, reads a path, so one built by hand (`{ parts = ["a/b", ""], absolute = False }`) means `a/b` to both. `folder.child name` is the path of `name` inside `folder`: the name is added as one part as written (`Path.childParts`: `(p.child n).parts = p.parts ++ [n]`), so through `normal` a name with `/` goes further in, `""` and `.` mean the folder itself and `..` the folder above (D3607). `folder.childPath other` appends a relative path's parts (`Path.childPathParts`), and is `other` itself when `other` is absolute (`Path.childPathAbsolute`). `path.show` (and `${path}`) joins the parts with `/`, giving `/` for the root and `.` for the starting folder. `path.name` is the last part, `path.parent` the path without it (both `None` for the starting folder and the root), and `path.extension` what follows the name's last `.`, unless that is its first character or nothing follows it (`None` for `.profile`, `notes.` and `..`). A relative path is relative to the folder the program was started in. `Path` has `==` and is `Ord` (`<`, `.sort`, `Set Path` and `Map Path` work on it): paths compare by their parts, as lists of texts, then `absolute`, relative before absolute.

`FileError` is `NotFound path | NotPermitted path | NotAFile path | NotAFolder path | NotText path | OtherError path message`: nothing there (or the folder it would go in is missing); refused by the system; a folder where a file was wanted (`read` or `write` of a folder); a file where a folder was wanted (`list` of a file, or a file in the middle of a path); bytes that aren't UTF-8; anything else, in the system's words, which differ between systems. Each holds its `path` (a shared field, so `error.path` works), and `error.show` (and `${error}`) is a sentence: `notes.txt: no such file or folder`. `result.mapError .show |> .orFail` turns one into `Fail`.

`Files.onDisk (prog: () -> {Files, IO | e} a): {IO | e} a` performs the operations on the real disk with the user's permissions (D3586, D4173): `def main(): {IO} () := Files.onDisk (() => …)`. `main` can't have `Files` in its own row (`E-MAIN-TYPE`, with a note naming `Files.onDisk`). It is a handler in std over four host operations (`IO.host`'s `file.read`, `file.write`, `file.list`, `file.info`; [proposals/host-abilities.md](proposals/host-abilities.md) §5.3), so `stitchwort run`, `run --native`, `run --reference`, `run --js` (with Node's `fs`, SW-7749) and built executables all perform it alike, with two differences under `--js`: an `OtherError`'s words are Node's, not the system's as Rust gives them, and a file too large for Node to hold as one string (about 512 MB) is an `OtherError`, where the others read up to 4 GB. (`run --js` still refuses a program that calls a host operation Node has no code for, `Net.real`'s: `E-JS-HOST`.) In the playground, and under `IO.simulate`, every operation is an `OtherError`. Checking, testing, `doc` and the language server never perform it, as they never perform `IO`.

`Files.simulate (disk: Disk) (prog: () -> {Files | e} a): {e} (Disk, a)` runs `prog` against a disk held in memory and gives the disk afterwards with the result. `Disk` is `{ files: Map Path Text, folders: Set Path, writes: List Path }`; `writes` holds the paths written so far, oldest first, normal, one entry per successful write even when the text didn't change; the starting folder and the root (the paths with no parts) are always folders. `Disk.empty` has nothing; `Disk.fromList [(path, text), …]` has those files and every folder they are in. `disk.read`, `disk.write`, `disk.list` and `disk.info` are the operations on it (`write` gives `Result Disk FileError`), with the same errors as a real disk's, except that a path with a `..` part is refused with `OtherError path "the pretend disk has no `..`"` (the host goes to the folder above), a relative path is never the same as an absolute one (`a.txt` isn't `/home/me/a.txt`), and there is never `NotPermitted` or `NotText`. A file's size is `text.utf8Length`, its length in UTF-8 bytes. In `Disk.fromList`, a path given as a file stays a file even if another is given under it. `==` compares disks by their files, folders and writes, so `after == before` says a program wrote nothing. Its laws hold by computing: `Files.simulatePure`, `Files.simulateRead`, `Files.simulateList`, `Files.simulateInfo`, `Files.simulateWriteOk` (a write the disk allows gives the new disk and `Ok ()`), `Files.simulateWriteErr` (one it refuses leaves the disk) and `Files.simulateReadThen` (a read followed by the rest of the program runs the rest on `disk.read path`). A test in the repository runs random scripts of operations on a temporary folder and on the model, on each runner, and checks they reply alike (`crates/cli/tests/running/files.rs`). `Files.tracing (prog: () → {Files | e} a): {Files | e} (List FileOp, a)` passes every operation on unchanged and gives the operations too, oldest first (`Reads path`, `Writes path`, `Lists path`, `Infos path`, each with a `path` field), so a test can count writes or show a file wasn't read: `Files.simulate disk (() => Files.tracing prog)`. A program with both abilities nests the handlers: `IO.simulate input (() => Files.simulate disk prog)` (docs/guide/08-abilities.md, "Files"; `docs/guide/examples/files.sw`).

### `Abort`

`Std.Abort` (`crates/elab/src/std/Abort/Abort.sw`) is an ability for giving up, as `do` over `Option` in Lean or `?` in Roc: code that may give up says `{Abort}`, reads each step's `Option` with `need`, and a handler decides what giving up means.

```
import Std.Abort (need, ensure, abort, toOption)

def turn (t: Text): {Abort} Int :=
  let (c, rest) := need t.uncons     -- a `None` stops the whole computation
  ensure (c == 'L' || c == 'R')
  let n := rest.toInt.orAbort        -- `need`, by dot notation
  if c == 'L' then -n else n

def parse (t: Text): Option Int := toOption (() => turn t)
```

- `Abort.need: Option a -> {Abort} a`, and `Option.orAbort` for dot notation (`o.orAbort`). `Abort.ensure: Bool -> {Abort} ()` gives up on `False`. `Abort.abort(): {Abort} a` gives up wherever a value of any type is expected.
- `Abort.toOption: (() -> {Abort | e} a) -> {e} Option a` and `Abort.orElse: a -> (() -> {Abort | e} a) -> {e} a` are the handlers. Other abilities pass through, so `{IO, Abort}` code works: what was printed before giving up stays printed (`examples/accept/abort.sw`).
- The operation is `Abort.stop: () -> {Abort} Empty`, for handlers of your own. Its result is `Std.Empty`, a `Type` with no values (`Empty.absurd: Empty -> a`), so no handler can resume it. In a proof, where a proposition is wanted, it is `stopped.impossible` (`Empty.impossible`); `Empty.absurd stopped` there is `E-UNIVERSE`, which says so, as for `Void.absurd` (`examples/reject/empty-absurd-proposition.sw`, `examples/accept/empty-impossible-proposition.sw`). (`Void` is a proposition, and an operation's result must be a type.) `abort()` is `Empty.absurd (stop())`.
- `Abort.toOption (() => need o) = o` and `Abort.orElse d (() => need o) = o.getOrElse d` hold for every `o`, by `byComputing` on each case (`Abort.toOptionNeed`, `Abort.orElseNeed`).

#### Proofs about a block that gave `Some`

A proof that knows `h: toOption (block) = Some v` (or `parse t = Some v`, for a `parse` defined as one) reads off what each step gave with one lemma per step, each continuing from the last one's `rest` (`examples/accept/abort-inversion.sw`):

```
def pickOrder (warehouse: Warehouse) (order: Order): Option Pick :=
  toOption (() =>
    let onHand := warehouse.stock.get order.item |> .orAbort
    let label := warehouse.locations.get order.item |> .orAbort
    let bin := warehouse.bins.get label |> .orAbort
    ensure (order.quantity <= onHand)
    { item = order.item, bin, quantity = order.quantity, left = onHand - order.quantity })

theorem pickStock ∀ (warehouse: Warehouse) (order: Order) (pick: Pick) (h: pickOrder warehouse order = Some pick):
    warehouse.stock.get order.item = Some (pick.quantity + pick.left) :=
  Abort.needEqSome h (onHand foundStock rest =>
    Abort.needEqSome rest (label foundLabel rest =>
      Abort.needEqSome rest (bin foundBin rest =>
        Abort.ensureEqSome rest (enough picked =>
          rewrite foundStock, <- Option.someInjective picked then
            rewrite (arithmetic: order.quantity + (onHand - order.quantity) = onHand) then byComputing))))
```

- `Abort.needEqSome h use`: the block starts with `need x` (or `x.orAbort`). `use` gets the value `u`, `x = Some u`, and `toOption` of the rest of the block (with `u` for the step) `= Some v`.
- `Abort.ensureEqSome h use`: the block starts with `ensure ok`. `use` gets `ok = True` and the rest.
- `Abort.thenEqSome h use`: the block starts with any `{Abort}` computation `t`, such as a call to a function of your own. `use` gets its value `u`, `toOption (() => t) = Some u` and the rest.
- Each is stated with `[goal: Prop]`, as `Option.flatMapEqSome` is, and the rest of the block is found from `h`'s type by unification, so nothing about the program is written twice. Pure `let`s between steps have already been substituted. The last step of a block has no rest: `rewrite Abort.toOptionNeed at rest` turns `toOption (() => need x) = Some v` into `x = Some v`, and a block that ends in a value leaves `Some e = Some v`, for `Option.someInjective`.
- The other way, every step succeeding gives the result by computing: with the steps' equations, `rewrite foundStock, foundLabel, foundBin, enough then byComputing` proves `pickOrder warehouse order = Some …`.
- [`cases`](#cases) takes a block apart too (`h: parseSmallOption s t = Some v`), when it can close every case by itself; these lemmas name what each step gave, for a proof that goes on from there.
- For `Fail.toResult (block) = Ok v`, the same with `Fail.needEqOk` (`need x msg`, `x.orFail msg`), `Fail.ensureEqOk`, `Fail.orFailEqOk` (`r.orFail`, for a `Result`: `r = Ok u`) and `Fail.thenEqOk`, closing with `Result.okInjective`. `Fail.toOption` is `toResult` with the message dropped (`Fail.toOptionToResult`).

### `Fail` and `Result`

`Std.Fail` (`crates/elab/src/std/Fail/Fail.sw`) is `Abort` with a message: code that may fail says `{Fail}`, and a failure says why ([proposals/errors.md](proposals/errors.md)). `Result a e = Ok (value: a) | Err (error: e)` is in the prelude, next to `Option`, so `Ok` and `Err` need no import, and results compare with `==`.

```
import Std (Fail)
import Std.Fail (fail, need, ensure, toResult)

def turn (t: Text): {Fail} Int :=
  let (c, rest) := need t.uncons "expected a turn, got nothing"
  ensure (c == 'L' || c == 'R') "expected L or R, got '${t}'"
  let n := rest.toIntOrFail          -- "expected a whole number, got '…'"
  if c == 'L' then -n else n

def parse (t: Text): Result Int Text := toResult (() => turn t)
```

- `Fail.fail: Text -> {Fail} a` fails wherever a value of any type is expected. `Fail.need: Option a -> Text -> {Fail} a`, and `Option.orFail` for dot notation (`o.orFail "msg"`). `Fail.ensure: Bool -> Text -> {Fail} ()` fails on `False`. `Fail.require: Bool -> Text -> {Fail} ProofBox (ok = True)` fails on `False` like `ensure`, and gives the lines after it the proof of `ok = True`, for a check the rest needs (a recursive call's decreasing measure, say): `let { proof = positive } := require (rounds != 0) "ran out"`. `ProofBox` (`Std.ProofBox`, in `Quot/Quot.sw`) is the one-field record `{ proof: p }` that lets an effectful function hand back a proof, which a function returning a proof directly can't. `Result.orFail: Result a Text -> {Fail} a` fails with the error.
- The handlers: `Fail.toResult: (() -> {Fail | e} a) -> {e} Result a Text`, `Fail.toOption` (drops the message), `Fail.orElse: a -> (() -> {Fail | e} a) -> {e} a` and `Fail.recover: (Text -> {e} a) -> (() -> {Fail | e} a) -> {e} a`. Other abilities pass through, so `{IO, Fail}` code works: what was printed before the failure stays printed (`examples/accept/fail.sw`).
- `Fail.context label prog` puts `label: ` in front of a failure's message, and is itself `{Fail | e}`: `context "line 3" (() => turn l)` fails with `line 3: expected L or R, got 'X1'`. The `fail` in its clause goes to the next handler out, as a clause's operations do.
- With `Abort`: `Abort.orFail msg prog` turns giving up into failing with `msg`, and `Fail.toAbort prog` turns failing into giving up (the message is dropped).
- `Throw err` (`import Std (Throw)`; not a default name) is `Fail` with an error of the program's own type: `Throw.throw: err -> {Throw err} a`, `Throw.need`, `Option.orThrow`, `Throw.ensure`, and `Result.orThrow` for a `Result a err`. The handlers: `Throw.toResult: (() -> {Throw err | e} a) -> {e} Result a err`, `Throw.toOption`, `Throw.orElse`, `Throw.recover: (err -> {e} a) -> …`, `Throw.catch` (its handler may throw the same type again), and `Throw.mapError: (err -> {e} other) -> (() -> {Throw err | e} a) -> {Throw other | e} a`. With `Fail`: `Throw.orFail describe prog` and `Fail.orThrow wrap prog`; `{Throw err, Fail}` is two separate ways to stop, handled in either order. A row holds `Throw` at one error type only (`{Throw A, Throw B}` is `E-DUPLICATE`), so a layer converts the layer under it at the call with `Throw.mapError`. Laws: `Throw.toResultThen`, `Throw.toResultMapError`, `Throw.toResultOrFail`, `Throw.toResultOrThrow`, `Throw.thenEqOk`, and `Throw.isItsResult t` (`t () = Result.orThrow (Throw.toResult t)`: a computation that can only throw is its result, thrown again).
- `Http` (`import Std (Http)`; every name is under `Http.`, and `import Std.Http (Request, Response, ApiError, Status)` and `import Std.Http.Method (Get, Post)` shorten them): the values of a service, with no network. `Http.Method`; `Http.Status` (200 to 599: `Http.Status.of 418` checked when compiled, `Http.Status.parse`, and names such as `Http.Status.notFound`); `Http.Header` and `Http.Headers` (a lower-case name and a value that can't hold a line end: `Http.Header.of` for literals, `Http.Header.parse` at run time; `headers.get name` in any case; printed, the value of `authorization`, `proxy-authorization`, `cookie` and `set-cookie` is `***`, so a request or response in a log line shows no token, while `==` and `get` see the value); `Http.Request` (`method`, `path` as segments, `query`, `headers`, `body: Bytes`; `request.json T` reads the body or refuses with a 400 `bad_body`); `Http.Response` (built with `Http.ok`, `Http.created`, `Http.respond status value`, `Http.noContent`, then `withHeader`, which refuses `content-length`, `transfer-encoding` and `connection`; `response.json T` for tests); `Http.ApiError` (`status`, `code`, `message`, `details`; one JSON body for every refusal, with `details` left out when it is `{}` or `null`) thrown with `Http.refuse status code message` or `Http.refuseWith … details`. A service is any `Http.Request -> {Throw Http.ApiError, Fail | e} Http.Response`; `Http.answer respond request: {e} Http.Response` runs one request (a refusal becomes its response, a `Fail` becomes the fixed 500 `Http.Response.failed`), and `Http.outcome` also gives the failure's reason, which is never in the response. HTTP/1.1 as bytes (`Http/Wire.sw`): `Http.read bytes (limits := …): (Http.Reading, Bytes)` gives `More`, `Complete request close` or `Refused refusal` (`import Std.Http.Reading (More, Complete, Refused)`) and the bytes left; it is strict, refusing with 400 a request whose end two programs could read differently (`Content-Length` twice with different values or beside `Transfer-Encoding`, a bare CR or LF, a folded header, a blank before a colon, no `Host` or two), with 501 a `Transfer-Encoding` other than `chunked`, and with 414, 431, 413 what passes `Http.Limits` (`requestLine` 8192, `headers` 32768, `headerLines` 100, `body` 1048576); the path is cut at `/` and then percent-decoded once. A path has one spelling (D4185; `Http.Target.read`, shared with the tests): an empty segment (`//`), a `.` or `..` segment, and an escape of a letter, a digit, `-`, `.`, `_` or `~` (`%61` for `a`) are 400; other escapes are read in either case and whether needed or not (`%2f` as `%2F`, `%40` as `@`), and a link is printed with capital hex and with `!$&'()*+,;=:@` as themselves (`Http.Link.encodeSegment`: `/users/ada@example.com`); a slash at the end is kept as a last, empty segment, so `/admin/` is another address than `/admin` (a 404 unless it has a route), and `/` alone has no segments. `Http.Reader.start`, `reader.feed bytes` and `reader.next` read a connection's requests as its bytes arrive, giving what `Http.read` gives and keeping their place, so asking costs in proportion to the new bytes; after a refusal, or a request that asks to close, the reader reads nothing more (`reader.isClosed`), and `reader.isIdle` says nothing of a next request has arrived (`Http.Reader.readingsAgree`, proved: fed a connection's bytes in any pieces and asked after each, the reader gives the readings that `Http.read` gives of the bytes so far, `Http.readings`; `Http.Reader.feedFeedAlike`, `Http.Reader.nextAlike`: how the bytes between two askings were cut makes no difference). `Bytes/Append.sw` has what appending does to `take`, `drop`, `startsWith` and `find` (`Bytes.findAppendFound`: what was found stays found; `Bytes.findAppendResumed`: a failed search goes on from the length less the pattern's, plus one). The reader also refuses, with 400: a `Host` that isn't a host name or address with an optional port; an absolute-form target (`http://host/path`) whose host isn't `Host`'s; a second copy of a header that holds one value (`authorization`, `content-type`, `cookie`, `user-agent`, `range`, `referer` and the others in `Http.Wire.once`); a header named like a framing header with `_` for `-`; and the characters U+0080 to U+009F, U+2028 and U+2029 in a decoded target or a header value. `CONNECT` is 501. `response.toBytes (method := …) (close := …)` (both required) writes a response, with the length counted from its body, no body for `HEAD`, 204 and 304, and length 0 with no body for 205; a header's name is a lower-case token; `refusal.toResponse` answers a refused request; `Http.Test.overBytes respond bytes` reads, answers and writes every request in `bytes`, and `request.toBytes` writes a request as a client would send it, for such a test (`Http.Test.overBytes routes.answer (Http.Test.get "/zones/2").toBytes`; the reader reads it back). Tests build requests with `Http.Test.get`, `Http.Test.post`, `Http.Test.postText`, `Http.Test.put` (a JSON body, as `post`) and `Http.Test.delete`, which read the target as the server does (escapes decoded) and take only one it reads: `Http.Test.get "/zones//2"` is `E-AUTO-FALSE`, and a target that isn't a literal needs a proof of `Http.Target.served target = True`. Laws: `Http.ApiError.toResponseStatus`, `Http.outcomeCases`, `Http.outcomeFailureHidden`. Guide: chapter 8, "A service without a network".
- `Http.serve (port := 8080) routes: {IO, Fail, Partial | e} ()` is a service's whole `main`: it listens (on this machine only, unless `(reach := Net.Interface.Everywhere)`), then takes one connection at a time, reads one request within `settings.requestTime` (30 s for the whole request) and its first byte within `settings.firstByteTime` (5 s: a connection that says nothing is then closed without an answer, since nobody else is served meanwhile), answers it as `Http.outcome` does, with a `date` header saying when (RFC 9110 §6.6.1; `response.dated now`, `Http.Date.text`; a handler's own `date` is kept), and closes the connection in stages (RFC 9112 §9.6: it stops sending, drops what the client still sends for `settings.drainTime`, 1 s, or `settings.drainBytes`, 256 KiB, then closes, so the answer isn't lost to a reset); it needs the proof `routes.respond` needs, that no route is hidden. A refused request gets its refusal, silence part-way a 408, a failing handler a 500; it prints `listening on 127.0.0.1:8080`, one line for each 500 with its reason, and `stopped` when it has stopped cleanly, and nothing else. A port that can't be listened on is a `Fail` at the start. It stops cleanly: on the first SIGTERM, SIGINT, SIGHUP or SIGQUIT it takes no more connections, finishes the request in hand and returns, so `main` ends with status 0; after `settings.stopTime` (8 s), or on a second signal, the program is ended as a signal always ended it (143 for SIGTERM). Once asked, a request still arriving has a quarter of `stopTime` to finish arriving before its 408 (the loop looks for the stop that often while it reads), and from when the stop is seen the answer is written and the connection drained within half of `stopTime` in all, not `settings.sendTime`, so a slow client doesn't cost the clean end. A handler still running at the limit does: the program is ended, and says `asked to stop 8s ago, and still answering GET /zones/{id: Nat}: ended` on the error stream (the route's address from `Http.Routes.lineFor routes request`, never the client's text; `Http.serveWith` says `a request`; host operation `stop.doing`). A write already under way when the signal comes keeps its `sendTime`. A client that sends for longer than the drain allows is reset, and on macOS and the BSDs loses an answer it hasn't read yet. `Http.serveOver host reach port settings respond: {Net, Fail, Partial | r} ()` is the same loop over `Net` with the clock and the printing passed in (`Http.Serve.Host`), which tests run against `Net.scripted`. `Http.serve` runs it on `Net.real` and `Clock.real` (`Clock.elapsed` for its limits, `Clock.pause` before trying a failed `accept` again), so it serves wherever there are sockets: not under `--js` or in the playground. `Http.serveWith (port := 8080) respond` is the same server for a service written as a function, `respond: Http.Request -> {Throw Http.ApiError, Fail, IO | e} Http.Response`; `Http.serve` calls it. Use `Http.serve` for a list of routes, and `Http.serveWith` when the handlers perform an ability of the program's own: the ability goes on `respond`'s arrow (`def respond (request: Http.Request): {Throw ApiError, Fail, Log} Response := Http.Routes.respond [...] request`) and is handled round the server, `Log.print (() => Http.serveWith respond)`. `respond` may perform `IO` too, so its handlers can print with nothing to handle. A list given to `Http.serve` can't: the server performs `IO` itself, a row holds an ability once, and the call is `E-DUPLICATE`, with a note that a function which performs `IO` itself was given an argument that performs `IO` too, and what to do; the same note is given at any call of a function that names an ability in its result and adds its argument's row to it (`{IO | e}`). Nor can a named list be given a row: `Http.Routes {Log}` and `Http.Routes Log` aren't types (`E-PARSE`, `E-ABILITY`, each saying that abilities go on a function's arrow), and a handler in `def routes: Http.Routes e` that performs `Log` is a mismatch shown as rows, "expected `Route e`, but this has type `Route {Log | _}`", at that handler. Guide: chapter 12, "Write a service".
- `Http.Routes` (`import Std.Http (Hole, Path, Route)`): routes as a list of values, written with pipes (D4178, D4183). `Path.from "parcels"` (or `Path.root`, for `/`) starts an `Http.FixedPath`, and `.at "new"` extends it; `.hole h`, `.query h`, `.body T` and `.request` make it an `Http.Path a`, where `a` is what the holes hold in order, a pair from the second on: `Path.from "parcels" |> .hole ParcelId.hole |> .at "events" |> .hole (Hole.nat "seq")` is a `Path (ParcelId, Nat)`. `Http.Hole a` says how a segment or query value is read and printed: `Hole.nat name` (digits with no zero in front, so `/zones/07` is not `/zones/7`: one address for each route, D4185), `Hole.text name`, `Hole.bool name` (exactly `true` or `false`: `?available=true`), `hole.as kind wrap unwrap` for a wrapper type, `hole.refine kind read show` for a type of some values only. `.query` gives an `Option`; `.body T` reads the JSON body, after the whole address has fitted; `.request` hands over the `Http.Request`. `path.link holes` prints the address (`Paths.event.link (ParcelId 7, 2)` is `/parcels/7/events/2`), percent-encoded by `Http.Link.encode`; a fixed path's is `path.link`; `path.parse target` reads one back. `routes.answer request` is `Http.answer routes.respond request`, one request to its answer as a server gives it, for tests. `Hole.text` takes any text that can be a segment, so not the empty text, `.` or `..` (`Http.Link.isSegment`): those three have no address, `path.link` writes one a server refuses, and `path.address holes` is `None` for them (use it where the text comes from outside). `Http.Request.to method path holes` is the request a route on the path answers (`Option`, `None` as for `address`), with a `.body` hole's value as its JSON body and a `.request` hole's headers and body (not its query, which only `.query` holes give); `Http.Test.to` is the same for a test, failing it where there is no address, and unlike `Http.Test.get` its address needn't be a literal. `Route.on method path handler` takes a handler of `a`; `Route.fixed method fixedPath (() => …)` is for a path with no holes. `Http.Routes e` is `List (Http.Route e)`: every handler's row is `{Throw Http.ApiError, Fail | e}`, so a service that performs nothing else writes `def routes: Http.Routes e := […]` (a row can't yet be written as a type's argument). `routes.respond` is the function `Http.answer` takes: routes are tried in order; no address is a thrown 404 `no_such_route`, other methods only a 405 `method_not_allowed` with an `allow` header (and `details.allow`), where `HEAD` is listed beside `GET`: a `Get` route answers `HEAD` too (RFC 9110 §9.3.2), its handler seeing the request with method `Head` and the server writing the status, the headers and the body's length without the body, unless the address has a `Head` route, which is then used wherever it is in the list; an unreadable query or body a 400 `bad_query` or `bad_body`; a query's message is in words for the client, `grams: expected a whole number, got 'heavy'`, from the hole's `expects` (`Hole.nat`: `a whole number`; `Hole.text`: `text`; `.as` keeps its hole's; `.refine kind` says `a ` and the kind). It takes `[auto reachable: Http.Routes.hidden routes = []]`, so a list in which an earlier route takes every address of a later one doesn't compile; `theorem …: Http.Routes.hidden routes = [] := byComputing` gives the message that names both, and `routes.respondUnchecked` skips the check. `routes.describe` lists them (`GET /parcels/{id: ParcelId} ?status: Stage`, `POST /quotes body: Ask`), `routes.under "admin"` nests them, `routes.allowed request` is what a 405 lists. `Http.ApiError` has `headers` (default none), added to its response. Laws: `Http.Hole.natReadShow`, `Http.Hole.boolReadShow`, `Http.Hole.textReadShow` (for a text that can be a segment), `Http.Hole.asReadShow`. Guide: chapter 8, "Routes". `Http.OpenApi.document title version routes` gives an OpenAPI 3.1 document for the list as `Json` (`.toText` writes it): each address and method (`HEAD` beside `GET`), each parameter with its hole's schema, each request body's schema from its type's JSON shape, and the library's own 400 and 500; what a handler answers isn't in it, since a handler gives a `Response`. Two body types of one short name and different contents (`Ask` in two namespaces) get an entry each, the later one numbered (`Ask2`) wherever it is referred to, and a type of the service's own called `ApiError` is `ApiError2`; `Http.OpenApi.renamed routes` lists them (`[("Ask", "Ask2")]`; `[]` for a test that wants every name its own). Routes that differ only in their holes (`/a/{id}`, `/a/{name}`) are one path, which is what OpenAPI takes them for, written with the first one's names; those of them that take one method are one operation whose parameter and body schemas are `anyOf` the routes' where they differ. An operation's id is made from its method and path (`getZonesById`); where two come out the same (`/a-b` and `/ab`), the later has a number after it (`getAb2`). A service that doesn't call it doesn't load it, and nothing serves it. `Http.OpenApi.undefined document` lists schema names referred to and not defined (`[]` for a test), `Http.OpenApi.operations document` the `METHOD /address` lines. **Facts about every answer** (`Http/RouteLaws.sw`, SW-7941): `Http.Routes.everyAnswer routes request holds notFound notAllowed each` proves `holds` of `routes.answer request` for any request from its holding of the library's 404 and 405 and of each route, one proof for each in the list's order then `()`: `Http.Route.onKeeps _ _ _ _ _ (value => …) (error refused => …)` for a `Route.on` (the handler's answer, then the refusal of a query or body that doesn't read), `Http.Route.fixedKeeps _ _ _ _ _ …` for a `Route.fixed`, `Http.Route.skips _ _ _ (rewrite looking)` for a route whose method isn't the request's (`Http.Route.takes`: a `Get` route takes `HEAD` too). `Http.Routes.everyRespond` is the same about `respondUnchecked`, for a property of the computation and not of its answer. The routes must be a named list (guide chapter 12, `everyAnswerIsJson`); routes inside a function whose handlers perform abilities can't be walked yet.
- `List.map: List a -> (a -> {e} b) -> {e} List b` takes a function that may perform abilities, such as `Fail`: `t.split ',' |> .map Range.parse` fails at the first piece that isn't a range. With a pure function the row is empty and it is the plain `map`. A pure function fits any row, so where two functions share a row it is the other that decides it: with `compose (g: b -> {e} c) (f: a -> {e} b): a -> {e} c`, `compose double parse` (`double: Nat -> Nat`, `parse: Text -> {Fail} Nat`) is `Text -> {Fail} Nat`, whichever comes first, and `compose double double` is pure (SW-5435, `examples/accept/pure-function-in-open-row.sw`). An effectful function still doesn't fit where a pure one is expected (`examples/reject/effectful-function-as-pure-in-row.sw`).
- `Map`'s and `Set`'s own `map`, `mapWithKey`, `filter`, `filterMap`, `partition`, `foldLeft`, `foldRight`, `any`, `all`, `count` and `sumBy`, and `Map.find`, `Set.find`, `Set.findMap` and `Set.flatMap`, take callbacks that may perform abilities, with `List`'s promises: effects run in key order (`foldRight`'s, largest key first), each entry's callback is called at most once, and `any` and `all` stop once decided. `scores.map Range.parse` fails at the first bad value. With a pure callback it is the tree walk it always was; with an effectful one it walks `toList` and rebuilds (`examples/accept/map-set-effectful-callbacks.sw`, docs/proposals/map-set-effectful-callbacks.md).
- `Text.toNatOrFail` and `Text.toIntOrFail` trim the text, read it, and otherwise fail with `expected a whole number, got 't'`, quoting the text as given. Messages start in lowercase, say what was expected and then what was found, and quote the found text in single quotes, which shows stray spaces.
- On `Result` (`import Std (Result)`, or by dot notation): `map`, `mapError`, `flatMap`, `toOption`, `getOrElse`, `isOk` and `traverse` (each element through a function, stopping at the first `Err`), and `Option.toResult o err`. `map`, `mapError`, `flatMap` and `traverse` take a function in any row and perform what it performs, as the `Option` helpers do. Lemmas: `Result.okInjective`, `Result.flatMapEqOk` (`r` held some `u`, passed to a continuation that gives the goal). A `Result` crosses to JavaScript as `{ $tag: "Ok"; value } | { $tag: "Err"; error }` (`examples/extract/results.sw`).
- The operation is `Fail.stop: Text -> {Fail} Empty`, for handlers of your own; `fail msg` is `Empty.absurd (stop msg)`.
- **`main` may return an `ExitStatus`** (D3616, SW-3402; `docs/proposals/exit-status.md`): `def main(): {IO} ExitStatus := …` ends the program with that status, under `stitchwort run` (machine, `--reference`, `--native`), `run --js`, `build` and `build --native` executables, and in the playground, which shows `exit status N` below the output when `N` isn't 0 (0 is an ordinary finish; `()` is status 0 too). `ExitStatus` is `{ code: Fin 256 }`: `ExitStatus.of n` (a written `n` below 256 needs no proof; `ExitStatus.of 300` is `E-AUTO-FALSE`), `ExitStatus.ofNatCheck n : Option ExitStatus` for a computed number, `ExitStatus.toNat`, `==`, `Show`, and the only named statuses `ExitStatus.success` (0) and `ExitStatus.failure` (1). `IO.simulate`, `Files.simulate` and any other handler hand the status back as the program's result, so a test reads it: `(IO.simulate [] prog).snd.toNat == 2`. A status that `run` passes on is the program's: `Fail` stays 1 and runtime errors stay 2, so a program's own 1 or 2 looks the same to the shell. Under `run --js` the worker can't exit with the status itself (70 to 72 are its own codes), so it exits 73 and leaves the number in the error file for the CLI (`EXIT_STATUS`). `examples/accept/main-exit-status.sw`.
- **`main` may leave `Fail` unhandled:** `def main(): {IO, Fail} () := …` (or `{Fail} ()`, or `{IO, Fail, Partial} ()`) runs under `stitchwort run`, `run --reference`, `run --js` and in the playground. The runner performs `Fail.stop` itself, as it performs `IO.print`: what was printed before stays, `error: <message>` goes to standard error (the playground shows it below the output), and the exit status is 1. Runtime errors (`E-IO`, `E-RESOURCE`) exit with 2. `E-RESOURCE` for recursion is the runner's depth budget: 2,000,000 pending calls on `stitchwort run`, 16,000,000 (or the most the 64 GiB native stack holds for the program's widest frame) on native code, `Limits::native_frames`. A handler round partial code gives a partial result, so `Fail.toResult` can catch a partial computation's failure, and `main` can leave it unhandled (`examples/accept/main-fail.sw`, `main-fail-partial.sw`).
- Proofs, each by `byComputing` on each case: `Fail.toResultPure` (`toResult (() => v) = Ok v`), `Fail.toResultFail` (`Err msg`), `Fail.toResultNeed` (`toResult (() => need o msg) = Option.toResult o msg`), `Fail.toResultEnsure`, `Fail.toResultOrFail` (`toResult (() => r.orFail) = r`), `Fail.toOptionNeed` and `Abort.orFailNeed`. About any computation, each by `match reify` ([Proofs about effectful code](#proofs-about-effectful-code)): `Fail.toResultThen t k` (`toResult (() => k (t ())) = Result.flatMap (toResult t) (x => toResult (() => k x))`), `Fail.toOptionThen` (the same with `toOption` and `Option.flatMap`), `Fail.toOptionToResult t` (`toOption t = (toResult t).toOption`), `Fail.isItsResult t` (`t () = Result.orFail (Fail.toResult t)`: a computation that can only fail is its result, failed again, for rewriting a call of a helper inside a larger goal), `Abort.toOptionThen`, and `Fail.toResultMap f xs` (`toResult (() => xs.map f) = Result.traverse xs (x => toResult (() => f x))`).

### `Each`

`Std.Each` (`crates/elab/src/std/Each/Each.sw`) is the ability for searches and choice: a computation picks an element (`each`), drops the current choice (`require`), and a handler runs the rest of it once for each element and collects every result, as Haskell's list monad does ([proposals/each-ability.md](proposals/each-ability.md)). It suits choices made inside helper functions, backtracking that chooses at each level, and choice mixed with other abilities (`Abort` inside or outside decides what giving up means). To build a list from other lists, with tests, use a [list comprehension](#list-comprehensions) instead: it is the same list as `flatMap`, `map` and `filterMap` calls, and proofs use their lemmas directly (docs/proposals/comprehensions.md, §7).

```
import Std (Each)
import Std.Each (each, require)

def pairs (n: Nat): List (Nat, Nat) := Each.collect (() =>
  let a := each (1 ..= n)
  let b := each (a ..= n)    -- may depend on `a`
  require (a + b == n)                -- drops this choice unless it holds
  (a, b))
```

- `Each.each: List a -> {Each} a` and `Each.require: Bool -> {Each} ()`.
- `Each.collect: (() -> {Each} a) -> List a` gives the results in order, the first choice varying slowest. `Each.collectIn: (() -> {Each | e} a) -> {e} List a` is the same with other abilities passing through; the handler outside decides, so `Abort` outside `Each` gives up on everything, and inside it gives up on one choice.
- The operations are `Each.fork: () -> {Each} Bool` (both answers) and `Each.stop: () -> {Each} Empty` (none); `each` is a loop of `fork`s. An operation can't be polymorphic, so there is no `each` operation of its own.
- Proofs: `Each.collectEach k xs` (`collect (() => k (each xs)) = xs.flatMap (x => collect (() => k x))`, by induction), `Each.collectRequire k ok` (`collect` of `require ok` then `k()` is `if ok then collect k else []`, by `byComputing` on each case), `Each.collectPure v` (`[v]`, by `byComputing`) and `Each.collectEachSelf xs` (`xs`).

### `Emit`

`Std.Emit` (`crates/elab/src/std/Emit/Emit.sw`) is the ability for reporting values as a computation goes: it says `Emit.emit x` wherever it finds something worth reporting (a log line, a printed number, an event), and a handler outside decides what happens to the items, as Unison's `Stream.emit` does and as Haskell's `Writer` does for a list ([proposals/emit-ability.md](proposals/emit-ability.md)). It suits an interpreter that prints, a turn that produces messages, and logging a search; for a list built from other lists use a [comprehension](#list-comprehensions), and for something the computation reads back, use state.

```
import Std (Emit)

def evensUpTo: Nat -> {Emit Nat} ()
  | Zero => Emit.emit 0
  | Succ m =>
    evensUpTo m
    if (Succ m) % 2 == 0 then Emit.emit (Succ m) else ()

test "evens" := Emit.items (() => evensUpTo 8) == [0, 2, 4, 6, 8]
```

- `Emit.emit: a -> {Emit a} ()`. A row holds one `Emit` of one item type; to report two kinds of thing, emit a sum type.
- `Emit.toList: (() -> {Emit a} r) -> (List a, r)` gives the items in emission order and the result, items first as in `IO.simulate`'s (output, result). `Emit.items` is just the items. `Emit.toListIn: (() -> {Emit a | e} r) -> {e} (List a, r)` is the same with other abilities passing through, and keeps the items in a reversed accumulator turned round once, so n items cost n steps.
- `Emit.fold init step: (() -> {Emit a | e} r) -> {e} (s, r)` folds the items as they come (`Emit.fold 0 (+)` sums, `Emit.fold 0 (n _ => n + 1)` counts, `Emit.fold Set.empty Set.insert` collects a set). `Emit.forEach f: (() -> {Emit a | e} r) -> {e} r` runs `f` on each item as it is emitted, with any other abilities: `Emit.forEach IO.print`. `xs.forEach Emit.emit` turns a list into a producer.
- The handler order decides what survives, as with `Each`: `Fail.toResult` inside `Emit.toList` keeps the items emitted before the failure, outside it loses them; `Emit.toList` outside `Each.collectIn` keeps what abandoned choices emitted, inside it each choice keeps its own.
- `option.forEach f` runs `f` on an `Option`'s value for what it performs, and does nothing for `None` (`ask.note.forEach IO.print`), as `list.forEach f` does for each element; `option.map f` would leave an `Option ()` to throw away.
- Proofs: `Emit.itemsAppend t u` (`items (() => (t (); u ())) = items t ++ items u` for every `t` and `u`, by induction on `Effect.AlwaysTree`: the Writer law), `Emit.itemsForEach xs` (`xs`), `Emit.itemsTwo`, `Emit.itemsEmit`, `Emit.itemsPure`, `Emit.toListEmit` and `Emit.toListPure` (by `byComputing`), `Emit.foldItems t init step` (`fold` is `foldLeft` over the items), and `Emit.foldEmit`, `Emit.foldPure`, `Emit.forEachPure`.

### `State`

`Std.State` (`crates/elab/src/std/State/State.sw`) is the ability for a value that changes as a computation runs: it reads the state (`get`), replaces it (`put`) or changes it (`modify`), and the handler outside starts it from an initial value and hands back the final one, as `State` does in Haskell and Koka ([proposals/state-ability.md](proposals/state-ability.md)). It suits a `map` or `filter` that also counts or remembers along the way (a seen-set, a counter, a seed); where a plain step function on a record is clearer, keep the explicit state.

```
import Std (State)

def firstSight (n: Nat): {State (Set Nat)} Bool :=
  if n ∈ State.get () then False
  else
    State.modify (.insert n)
    True

def dedupe (xs: List Nat): List Nat := State.eval Set.empty (() => xs.filter firstSight)
```

- `State.get: () -> {State s} s`, `State.put: s -> {State s} ()` and `State.modify: (s -> s) -> {State s} ()`. `modify` is an operation of its own, not `put (f (get ()))`, so the handler applies `f` to the state it holds and a unique array or map in the state is updated in place. `State.gets f` reads through `f`, and `State.update f` (`f: s -> (a, s)`) returns a result and sets the next state.
- `State.run init: (() -> {State s | e} a) -> {e} (s, a)` gives the final state and then the result, state first as `Emit.fold` gives (folded value, result) and `Emit.toList` and `IO.simulate` give what the handler collected, then the result. `State.eval init` is just the result and `State.exec init` just the final state. Other abilities pass through.
- A row holds one `State` of one state type; two of the same type in one computation are not two variables, the inner handler answers both.
- The handler order decides what survives, as with `Each` and `Emit`: `Fail.toResult` inside `State.run` keeps the state as the failure found it, outside it loses it.
- Proofs: `State.runThen t k init` (`run init (() => k (t ()))` is `run` of `t`, then `run` of `k` from the state `t` left, for every `t` and `k`, by induction on `Effect.AlwaysTree`), `State.runMap`, `State.mapLength f xs init` (a `map` with a stateful callback keeps the list's length), `State.putGet`, `State.modifyGet`, `State.putPut`, `State.updateRun`, `State.getPure` and `State.runPure` (by `byComputing`).

### `Random`

`Std.Random` (`crates/elab/src/std/Random/Random.sw`) is a pure pseudo-random generator, SplitMix64 on a `Nat` state below 2^64, not for cryptography. The pure steps take the seed and give the number and the next seed: `Random.next seed`, `Random.below seed bound` (from 0 up to, not including, `bound`), `Random.between seed low high` (both ends included) and `Random.chance seed chances` (a `Bool`, true one time in `chances`), each a `Pair`. A seed comes from `IO.randomSeed ()` (fresh each run, 0 under `IO.simulate`) or is any number in a test.

To avoid passing the seed by hand, the draws are also functions in the `{State Nat}` row, the seed being the state ([`State`](#state)): `Random.draw ()`, `Random.drawBelow bound`, `Random.drawBetween low high` and `Random.drawChance chances`, run by `Random.run seed prog` (the next seed and the result) or `Random.eval seed prog` (the result). There is no `Random` ability of its own: it would be `State Nat` under another name, so every `State` law applies as it stands; a program that needs another `Nat` state beside the seed passes the seed by hand. `Random.drawRun`, `drawBelowRun`, `drawBetweenRun` and `drawChanceRun` say that a draw is the pure step with the seed read and written around it.

### Proofs about effectful code

A handler applied to a computation whose shape is known computes, so a proof about `Fail.toResult (() => need o msg)` splits on `o` and is `byComputing` in each case. A law about *any* computation `t: () -> {Fail} a` needs to split on what `t` does. `match reify t with` does that, with clauses written as a handler's ([proposals/proof-reification.md](proposals/proof-reification.md)):

```
theorem Fail.toResultThen ∀ (t: () -> {Fail} a) (k: a -> {Fail} b):
    Fail.toResult (() => k (t ())) = Result.flatMap (Fail.toResult t) (x => Fail.toResult (() => k x)) :=
  match reify t with
    | return x => byComputing          -- `t` finished with `x`
    | Fail.stop msg, _ => byComputing  -- `t` failed with `msg`
```

- In each clause, `t ()` in the goal (and in the types of the variables in scope) is replaced by what it did, as a `match` on an expression generalises it ([`match`](#match)), so the handlers in the goal compute. The `return` clause may write `_` for its result when it doesn't use it: `| return _ => byComputing`. The second name in an operation's clause (`_` here) is the rest of the computation, a function from what the operation returns: `| State.get (), rest =>` has `rest: s -> {State s} a`.
- **A helper inside a larger goal.** `match reify (() => authenticate request) with` splits on what that call did wherever the goal holds it, under whatever handlers it runs there, and in the hypotheses: the helper isn't unfolded, changed or given a lemma, since its row says all it can do. When `cases` stops inside such a helper, or takes a call of one apart as data, its error offers this split (`examples/reject/cases-stuck-in-helper.sw`). For a helper that can only stop, `Throw.isItsResult t` (`t () = Result.orThrow (Throw.toResult t)`) and `Fail.isItsResult t` say the same as an equation to `rewrite` with (`docs/guide/examples/proofs.sw`, `reify-helper` and `reify-law`).
- The thunk is a function `() -> {A, B} t` or written in place, `match reify (() => f x) with`. Its row must list its abilities and be closed: `{Fail}` or `{State Nat, Fail}`, not `{Fail | e}` or `{e}`, and not `Partial` (`E-REIFY`). There must be a `return` clause and one clause for each operation of the row (`E-NONEXHAUSTIVE`); an operation of an ability not in the row is `E-ABILITY`.
- It splits once: the first thing the computation does. Laws about computations that resume (`State`) by induction on everything they do aren't supported yet.
- **Proofs only.** `reify` may be used only in a declaration whose result is erased: a `theorem`, or a `def` whose type ends in `Prop` or a type (`def Finished (t: () -> {State s} a): Prop := match reify t with …`), including the local definitions and `match`es inside it. Anywhere else (a `def` that computes data, a `test`, an `instance`, an `export`) it is `E-PROOF-ONLY`: what it gives depends on how a computation is represented, so it must never run. To act on a failure at run time, use a handler.
- **Programs can't take a computation apart either.** `Effect.Comp`'s constructors (`Done`, `Call`) and the definitions that match on it (`Effect.foldComp`, `Effect.bind`, `Effect.translate`, `Effect.runPure`) may be named only in a declaration whose result is erased (the same test), or in a signature or a type. In a `def` that computes data, a `test` or an expression it is `E-PROOF-ONLY`; the standard library is exempt. A program can still pass a computation as a thunk, run it, and give it to a handler: that is all it can do with one. A hand-written tree is only for proofs, and a predicate about one is a `Prop`:

  ```
  def IsDone [a: Type]: Effect.Comp Effect.NoOp Effect.NoRes a -> Prop
    | Done value => Unit
    | Call () rest
  ```
- `reify` is a keyword only right after `match`; elsewhere it's an ordinary name. `match h: reify t` is refused: the equation would be between computations, whose type has no spelling.
- `examples/accept/reify-fail.sw` has the laws, `Fail.toResultMap` (by induction on the list, with a split on `f x` and then on the rest), and one-step splits of a user's `State` computation.

## `Text` helpers

Characters are Unicode scalar values, as for `Text.length`. The text comes last.

- `Text.take t n`, `Text.drop t n`: the first `n` characters, and the rest (all of `t`, or `""`, if it is shorter).
- `Text.get t i`: the character at index `i`, counting from 0, or `None` past the end. `Text.getOr t i c` gives `c` past the end instead, and `Text.getLt t i` takes a proof that `i < t.length`, found by `auto`, as `Array`'s do.
- `Text.utf8Length t`: the bytes `t` takes as UTF-8 (one to four a character, `Char.utf8`): `"é→".utf8Length` is 5. A file's size in `Files`.
- `Text.slice t from to`: the characters from `from` up to, not including, `to` (`"hello".slice 1 3` is `"el"`); it stops at the end, and is empty when `to ≤ from`. Its definition is `(t.drop from).take (to - from)`.
- `Text.concat ts`: the texts one after another, one new text of the total length (`Text.joinWith ts ""`).
- **Cost when run.** On the machine, native code and built executables a text is a shared buffer of characters with a start and a length, so `get`, `getOr`, `getLt`, `slice`, `take`, `drop`, `uncons` and `length` take O(1) and a slice copies nothing (a slice of at most 32 characters, cut from a buffer of 1,024 or more, is copied, so a short piece doesn't keep a large text alive). `++` copies both sides, so a loop of appends is quadratic; join the pieces once with `Text.concat`. The checker and `run --reference` run the definitions, on the list of characters. Under `run --js` a text is a JavaScript string: `length`, `take` and `drop` walk it, and `get`, `getOr`, `getLt`, `slice` and `concat` run their definitions.
- `Text.count t p`, `Text.any t p`, `Text.all t p`: how many characters satisfy `p`, whether some do, and whether all do; each is the `List` version on `Text.toList`, and a lemma says so.
- `Text.startsWith t p`, `Text.endsWith t s`, `Text.contains t p`: `Bool`s. The empty text starts, ends and occurs in every text.
- `Text.stripPrefix t p`, `Text.stripSuffix t s`: `Some` of `t` without `p` (or `s`), or `None`.
- `Text.splitOn t sep: NonEmptyList Text`: splits at each whole occurrence of `sep`, left to right without overlaps: `"a, b".splitOn ", "` is `["a", "b"]`, `"aaa"` on `"aa"` is `["", "a"]`. There is always at least one piece, which is why the result is a `NonEmptyList`: `.head` and `.last` are values, and `.toList` goes back to a `List` ([`Text.splitToList`]). An empty `sep` doesn't split: the result is `[t]` (as Lean's `String.splitOn`). `Text.split t c` splits on one `Char`, and gives a `NonEmptyList` too (`"".split ','` is `[""]`); `Text.splitList t c` is the same pieces as a plain `List`, and `Text.join (t.split c).toList c = t` (`Text.joinSplit`). `Text.splitOnce t sep` splits only at the first occurrence: `"line 3, column 9: x".splitOnce ", column "` is `Some ("line 3", "9: x")`, and `None` if `sep` doesn't occur or is empty.
- These take the text being examined first and the pattern second, so `line.stripPrefix "L"`, `line |> Text.stripPrefix "L"` and `Text.stripPrefix line "L"` all say the same: `Some` of `line` without a leading `"L"`. Read `t.startsWith p` as "`t` starts with `p`"; `p.startsWith t` is the other way round and type-checks, since both are `Text`, so mind which one is the subject.

Proved: `Text.stripPrefix (p ++ t) p = Some t`, `Text.startsWith (p ++ t) p = True`, `Text.take t n ++ Text.drop t n = t`, `t.slice from mid ++ t.slice mid to = t.slice from to` for `from ≤ mid ≤ to` (`Text.sliceAppend`), `(t.slice from to).length = to - from` for `to ≤ t.length` (`Text.lengthSlice`), and `(Text.concat ts).toList = List.concat (ts.map Text.toList)`.

## `Option` helpers

`Std.Option` (`crates/elab/src/std/Option/Option.sw`) has the helpers that save a nested `match` on an `Option`. All are reached by dot notation or a pipe (`x |> .filter p`), and each is defined by matching on its options, so a proof can `match e:` on them.

- `Option.map x f`, `Option.flatMap x f`, `Option.getOrElse x d`: the value changed, changed to an option, or the default. `Option.fold x none some` is `none` for `None` and `some v` for `Some v`.
- `Option.isSome x`, `Option.isNone x`: `Bool`s. `Option.any x p` is `False` for `None`, `Option.all x p` is `True`, and both are `p v` for `Some v`. `Option.filter x p` keeps `Some v` only when `p v`.
- `x.orElse y` is the first `Some` of the two. `x.merge both y` (same type) and `x.alignWith left right both y` (two types) combine two options: a lone value stays (through `left` or `right` for `alignWith`), two values go through `both`, and neither gives `None`.
- **Abilities.** Each helper that takes a function (`map`, `flatMap`, `filter`, `any`, `all`, `fold`, `merge`, `alignWith`, `map2`, `map3`, `map4`) takes one in any row and performs what it performs, as `List.map` does (`f: a -> {e} b`, result `{e} Option b`): in a `{Fail}` function, `x.map (n => if n < 100 then n * 2 else Fail.fail "too big")` fails for `Some 400`. A pure function makes a pure call, the same term as before (SW-5323, `examples/accept/let-arrow-effectful.sw`).
- Lemmas: `Option.someInjective`, `Option.orElseEqSome` (`x.orElse y = Some v` means `x = Some v`, or `x = None` and `y = Some v`), `Option.mapEqSome`, `Option.flatMapEqSome` (`x` held some `u`, passed to a continuation that gives the goal) and `Option.filterEqSome` (`x = Some v` and `p v = True`), with `Option.orElseNone`, `Option.orElseSome` and `Option.noneOrElse` for computing.

## Grid helpers

For puzzles over a grid of rows. A row of a known width is a `Vec a width`. The row comes first and the fill or pad value after it, so dot notation reads `row.shiftRight 0`.

- `Vec.shiftRight v fill`: element i moves to i + 1, the last element drops off and `fill` comes in at the front (`[1, 2, 3]` gives `[0, 1, 2]`). `Vec.shiftLeft v fill` is the other way round (`[2, 3, 0]`).
- `Vec.around v pad f`: `f left x right` for each element and its two neighbours, with `pad` past either end. It is `Vec.zipWith3 (v.shiftRight pad) v (v.shiftLeft pad) f` (`Vec.aroundShifts`), in one pass.
- `Vec.tabulate n f`: `[f 0, …, f (n - 1)]`, where `f` takes a `Fin n` (as `Vec.get` does).
- `List.transposeFill rows fill`: pads every row with `fill` to the longest row's length (`List.maxLength rows`), then transposes, so no column loses a cell. `List.transpose` keeps only as many columns as the first row is long.
- These are in `std/Vec/Grid.sw` and `std/List/Grid.sw` (`tabulate` is in `Vec.sw`). A program loads those files only if it uses one of these names.

The lemmas read a result one index at a time with `Vec.getOr v i d` (element i, or `d` past the end; it is `List.getOr v.toList i d`), which is the form a proof about one column rewrites with. `i < n` is the row's width. The left neighbour is written `Vec.getOr (VCons pad row) i pad`: at `Succ c` it computes to `Vec.getOr row c pad`, and at 0 it is `pad`.

- `Vec.getOrShiftRight v i d fill (h: i < n)`: index i of `v.shiftRight fill` is `Vec.getOr (VCons fill v) i d`.
- `Vec.getOrShiftLeft v fill i`: index i of `v.shiftLeft fill` is index `Succ i` of `v`, with `fill` as the default, at every i. `Vec.getOrShiftLeftLt` takes any default and needs `i < n`.
- `Vec.getOrAround v i d pad (h: i < n) f`: index i is `f` of indices i - 1, i and `Succ i`, read with default `pad`.
- `Vec.getTabulate` (`Vec.get (Vec.tabulate n f) i = f i`) and `Vec.getOrTabulate d n f i h` (`= f (Fin.ofNatLt n i h)`).
- `Vec.getOrZipWith` and `Vec.getOrZipWith3`: index i is `f` of index i of each input, when `f` maps the defaults to the default; `Vec.getOrMap` the same for `map` (default `f d`). `Vec.getOrReplicate`: copies of x read with default x are x. `Vec.getOrPast`: past the end, `getOr` gives the default. `Vec.getOrGet`: in range it is `Vec.get`. `Vec.headOrGetOr`: `headOr d v` is index 0.
- `Vec.extGetOr u d v h`: vectors equal at every index are equal. `Vec.sumByGetOr v d f`: `v.sumBy f` is the sum of `f` of index i over `List.range 0 n`.
- `List.transposeFillCell rows fill c r`: row r of column c is `List.getOr row c fill` of row r, with no bounds on r or c (cells past the ends are `fill` on both sides). `List.transposeFillColumns` states the whole result as columns read by index. `List.getOrTransposeFill` gives column c as a list. `List.lengthTransposeFill`, `List.lengthColumnTransposeFill` and `List.lengthLeMaxLength` give the lengths.

## Number and collection helpers

Smaller std functions that are easy to miss. Each has a doc comment and its lemmas in std.

- `Nat.bitLength n`: the binary digits of `n`, 0 for 0 (`Nat.bitLength 255` is 8, `256` is 9): the halvings it takes to reach 0, so one step per bit. It is the smallest `k` with `n < 2 ^ k` (`Nat.ltPowBitLength`, `Nat.bitLengthLeOfLt`). `Nat.ceilLog2 n` is the smallest `k` with `n ≤ 2 ^ k` (`Nat.lePowCeilLog2`, `Nat.ceilLog2LeOfLe`). `Nat.nextPowerOfTwo n` is that `2 ^ k` (`40000` gives `65536`, `0` gives `1`). `Nat.reverseBits width n` reverses the low `width` bits (`Nat.reverseBits 3 1` is 4), the reordering of an in-place FFT.
- `xs.maxBy f` and `xs.minBy f` pick the FIRST element on a tie, silently. `xs.maxAllBy f` and `xs.minAllBy f` give every element tied for the largest (smallest) key, in list order, and `[]` for an empty list, so a caller can insist on one winner: `match xs.maxAllBy f with | [best] => …`. `List.memMaxAllBy` says `x ∈ xs.maxAllBy f ↔ x ∈ xs ∧ ∀ (y ∈ xs) => f y ≤ f x`, `List.maxByHead` that `maxBy` is its `head`, `xs.maxUniqueBy f` (and `minUniqueBy`) is `Some x` only for a single strict winner in one pass (`None` if empty or tied; `List.maxUniqueByAllBy`: it is `Some x ↔ xs.maxAllBy f = [x]`), `NonEmptyList.minMaxOf` gives the smallest and largest key as a `Pair`, and `List.maxBySome` and `List.maxByNotNone` what `maxBy` finds (each has a `min` twin).
- `Map.maxBy m f` and `Map.minBy m f` (`f: k → v → b`, `b` ordered): the entry `(k, v)` with the largest (smallest) `f key value`, `None` for an empty map. `Map.maxKeyBy` and `Map.minKeyBy` give only the key. Among equal results the smallest key wins, the first in key order, as for `List.maxBy` (`Map.maxByToList`, `Map.maxKeyByMaxBy`). `f` takes the key and the value, like `Map.find`'s.
- `Map.maxKeysBy m f` and `Map.minKeysBy m f`: every key tied for the largest (smallest) `f key value`, in key order, `[]` for an empty map (`Map.memMaxKeysBy`); `Map.maxBySome`, `Map.maxKeyBySome` and their `NotNone` lemmas say what `maxBy` and `maxKeyBy` find.
- `List.dedupAdjacent xs` drops each element equal to the one before it (`[1, 1, 2, 1].dedupAdjacent` is `[1, 2, 1]`); `List.dedupAdjacentAfter previous xs` also compares the first with `previous`. For every repeat to go, use `List.unique` (an `Ord` type, first occurrence kept) or `List.uniqueDecEq`. There is no bare `dedup`: `.dedup` says "did you mean `unique` or `dedupAdjacent`".
- `xs.slice from until`: the elements from index `from` up to, not including, `until` (`[10, 20, 30, 40].slice 1 3` is `[20, 30]`), as `Text.slice` is for texts: `(xs.drop from).take (until - from)`, stopping at the end and empty when `until ≤ from`. Lemmas (`std/List/Slice.sw`): `List.lengthSlice` (`until - from` elements when `until ≤ xs.length`), `List.lengthSliceMin` (`Nat.min (until - from) (xs.length - from)` at any bounds), `List.slicePast` (`[]` when `xs.length ≤ from`), `List.getSlice` (index `i` is `xs.get (from + i)` when `i < until - from`), `List.getSlicePast` (`None` from `until - from` on) and `List.memSlice`; with `List.lengthTakeMin` (`(xs.take n).length = Nat.min n xs.length`) and `List.lengthDropSub` (`(xs.drop n).length = xs.length - n`).
- `Array.getOrModify array j f i d (inside: i < array.size)`: after `array.modify j f`, index `i` is `f` of the old element when `j == i` and the old element otherwise. `List.lastSome first rest` says that a list with a first element has a last one, `List.existsOfCountPositive xs p (0 < xs.count p)` that a positive count has an element that passes.

## `decreasing`

A definition (or theorem) whose recursion isn't on a piece of an argument
says why it ends: `decreasing e` after the result type, before `:=` or the
arms, where `e` is a `Nat` of the parameters named in the header
(docs/proposals/well-founded-recursion.md, stage 1). Every recursive call
needs a proof that `e` is smaller there: `auto` finds one in scope, or the
call gives it as `[decreasing := proof]`.

```
def digitsOnto (n: Nat) (acc: List Nat): List Nat
    decreasing n
:=
  if big: 9 < n
  then digitsOnto (n / 10) ([n % 10, ..acc]) [decreasing := Nat.divTenLess n big]
  else [n, ..acc]

-- The guard style: the `if` puts its condition in scope, and `auto` finds it.
def halvings (n: Nat) (count: Nat): Nat
    decreasing n
:=
  let next := n / 2
  if next < n then halvings next (count + 1) else count

-- A theorem recursing on the same measure; `evens.unfold n` is `evens n`'s
-- own equation.
theorem evensShort ∀ (n: Nat): List.length (evens n) <= n
    decreasing n
:=
  rewrite evens.unfold n then
  match n with …
```

- `:=` may start a line of its own after `decreasing e`, at the
  declaration's column. On one line: `def f (n: Nat): Nat decreasing n := …`.
- **A plain `if` gives its condition to the recursive calls under it**
  (docs/proposals/decreasing-with-hypothesis.md, stage 1): `c = True` in the
  `then` branch and `¬(c = True)` in the `else` for a `Bool` `c` (`if
  Nat.leq (i + 1) bound then f bound (i + 1) else i`, which `omega` proves
  from it), or the proposition and its negation for one such as `a % b < b`,
  as `if _: …` would. Naming it, `if h: …`, is needed only to use `h` in a
  proof written out. `f.unfold` shows such an `if` as written, a plain `if`
  with no proof, wherever only the calls' proofs used the condition; one
  whose condition something else uses, or that sits inside a function passed
  to another (`xs.map (x => if … then f … else …)`), or in an `if`'s
  condition, shows the `if _:` form, as an `if h:` always does. An `if`
  whose branches don't use its condition is the plain `if` as before
  (`examples/accept/decreasing-plain-if.sw`). If the compiler fails to
  generate this form for a definition, which would be a bug in it, the
  definition still checks, `f.unfold` shows the step `decreasing` made
  (every such `if` in the `if _:` form, every `match` with its equation),
  and `W-DECREASING-UNFOLD` says so.
- **A `match` gives its equation to the recursive calls in its arms**
  (stage 2), named or not: in `match set.popMin with | Some (least, rest)
  => f rest …`, the call's proof has `set.popMin = Some (least, rest)` in
  scope, as `match found: …` would give it, and `match n - k with | Succ j
  => f n (k + 1)` with `decreasing n - k` is proved by `omega` from `n - k
  = Succ j` alone. A fact that only a lemma turns into the decrease needs
  the name, to pass it: `match found: set.popMin with | Some (least, rest)
  => f rest … [decreasing := Set.sizePopMin set least rest found]`; the
  `E-DECREASING` message lists an unnamed one as "(this `match`'s arm)".
  `f.unfold` shows the `match` without its equation, wherever only the
  calls' proofs used it (or a `let` only they used, such as `let fewer :=
  Set.sizePopMin …`), so a proof about `f` matches on the same scrutinee,
  or rewrites it (`rewrite f.unfold x, popped then …`), as on any other: no
  `E-MATCH-MOTIVE`. A plain `if` in such an arm is shown plain too. A
  `match` inside a function passed to another (`xs.map (x => match … with
  …)`) keeps its equation in `f.unfold` if a call's proof used it.
  The unnamed equation is in scope for every proof in the arm, not only
  the decrease proofs: if another proof uses it (`predOf (n - k) arithmetic`),
  `f.unfold` keeps it too, and says so by naming the `match`
  (`examples/accept/decreasing-match-fact.sw`).
- **A pair of measures**, `decreasing (m1, m2)`, is lexicographic (stage
  3d): every recursive call makes `m1` smaller (and `m2` may then be
  anything), or keeps `m1` the same and makes `m2` smaller. A call's proof
  is a `Nat.LexLess (m1 new) (m2 new) (m1 old) (m2 old)`, written
  `Nat.LexLess.First h` (with `h: m1 new < m1 old`) or `Nat.LexLess.Second
  byComputing h` (with `h: m2 new < m2 old`, the first the same), or found:
  `[decreasing := arithmetic]` tries the first and then the second from the
  arithmetic facts in scope, and `auto` (no proof given) does the same from
  the hypotheses in scope, so a guard works as for one measure. A recursive
  call may sit in another's arguments, as in Ackermann's function:

  ```
  def ack (m: Nat) (n: Nat): Nat
    decreasing (m, n)
  :=
    match m, n with
      | Zero, n => n + 1
      | Succ k, Zero => ack k 1 [decreasing := arithmetic]
      | Succ k, Succ j => ack k (ack (Succ k) j [decreasing := arithmetic]) [decreasing := arithmetic]

  -- Two counters, guard style: `auto` builds each call's proof from the `if`.
  def minutesLeft (hours: Nat) (minutes: Nat): Nat
    decreasing (hours, minutes)
  :=
    let earlierMinute := minutes - 1
    let earlierHour := hours - 1
    if fewerMinutes: earlierMinute < minutes then 1 + minutesLeft hours earlierMinute
    else if fewerHours: earlierHour < hours then 1 + minutesLeft earlierHour 59
    else 0
  ```

  Both parts are `Nat`s of the header's parameters. A measure of **three
  or four parts**, `decreasing (a, b, c)` or `decreasing (a, b, c, d)`, is
  the same: each call makes some part smaller and keeps every part before
  it (the parts after it may grow). Its proof is a `Nat.LexLess3 a1 a2 a3
  b1 b2 b3` (or `Nat.LexLess4`), written with the part that got smaller,
  after a `byComputing` for each part before it: `Nat.LexLess3.First h`,
  `Nat.LexLess3.Second byComputing h`, `Nat.LexLess3.Third byComputing
  byComputing h` (and `Nat.LexLess4.Fourth` with three); `arithmetic` and
  `auto` find one as for a pair (`examples/accept/decreasing-lex-triple.sw`).
  Five parts or more is an error. Write a proof with the constructors rather than a lemma
  that takes the numbers as arguments: `stitchwort test` computes a lemma's
  number arguments, and with a nested call one of them is the inner call's
  result, computed again at every level (`examples/accept/decreasing-lex.sw`).
- `f.unfold: (x…) -> f x… = <the body, with f in its recursive calls>` is
  generated for every `def` with `decreasing` (not for a theorem). `f x`
  doesn't unfold by itself on an argument that isn't known; `rewrite
  f.unfold x in` takes one step. On known arguments it computes: tests and
  `byComputing` work as for any definition.
- A recursive call may be inside a function passed to another, when that
  one has a **congruence lemma** (stage 3a): `List.sumBy xs (d => if h: d < n
  then weight d else 0)` needs the proof of `d < n` like any recursive
  call (here `h`), and the compiler's own proofs use `List.sumByCong`. The
  lemma is found by name, the function's own name and `Cong`, beside it, and
  must say: given the function's parameters in order, each function
  parameter twice (`f1`, `f2`), and then `(x…) -> f1 x… = f2 x…` for each,
  the two calls are equal. `std` has `List.mapCong`, `List.foldLeftCong`,
  `List.sumByCong`, `List.filterMapCong` and `List.occurrencesCong`; your
  own functions can have them too:

  ```
  theorem List.sumByCong ∀ [auto add: Add b] (xs: List a) (f1: a -> b) (f2: a -> b) (ef: (x: a) -> f1 x = f2 x):
      List.sumBy xs f1 = List.sumBy xs f2
  ```

  The function may be in a `let`, take several arguments (`List.foldLeft
  (acc x => …)`), `match` on its argument, and sit inside another such
  function; a `theorem` with `decreasing` may recurse inside any function
  (it needs no lemma).
- In a function with an ability (`{Fail} Nat`), recursive calls work as in
  a pure one: one after another in `let`s (each later step is a function
  passed to `Effect.bind`, whose lemma is `Effect.bindCong`), with
  `[decreasing := …]`, and in dot form. The same holds in a function
  polymorphic in its row (`(g: Nat -> {e} Nat): {e} Nat`), whose steps are
  passed to `Effect.bindDv` or `Effect.bindIn`: their congruences can't be
  stated in source (an equation between computations in a row variable is
  run, not compared), so `decreasing` builds them itself from
  `Quot.funext`, and the kernel checks them. A partial definition
  (`{Partial} Nat`, `{Fail, Partial} Nat`) may say `decreasing` too, for
  its own recursion: its steps are passed to `Effect.bindD`, and after a
  `let` with a fact to `Effect.bindAlwaysD`, whose congruences `decreasing`
  builds the same way (`examples/accept/decreasing-partial-row.sw`).
- When there's no cheap guard to test, `List.attach` (stage 3b) gives the
  function its proof instead: `xs.attach` is the elements of `xs`, each a
  `List.Member a xs`, a record of the element (`value`) and the proof that
  it's in `xs` (`isIn: List.Mem value xs`). A fact about membership turns
  `isIn` into the decrease, written in the call:

  ```
  0 ..< n |> .attach |> .sumBy (({ value = d, isIn }) =>
    if Nat.divides d n then f d [decreasing := And.right ((List.memRange d 0 n).forward isIn)] else 0)
  ```

  `List.Mem x xs` is `List.Any (y => y = x) xs`, so on a written-out list
  it computes to a chain of `Or`s. The facts: `List.memRange` (`a <= x`
  and `x < b` in `List.range a b`, an `↔`; `List.memRangeFrom` is the same
  for `List.rangeFrom c s`), `List.memFilter`, `List.memMap`,
  `List.memMapAny` and `List.memAppend`. Once the call is made the proofs
  can be dropped: `List.attachValues`, `List.sumByAttach` and
  `List.mapAttach` say that mapping or summing over `e.value` is the same
  as over `xs`. At run time `attach` builds the list of records (returning
  `xs` itself is a later optimisation).
- Refused, with `E-DECREASING`: a recursive call `auto` can't prove smaller
  (the message shows the goal and the hypotheses in scope); one inside a
  function passed to a function with no congruence lemma, or one of the
  wrong shape (the message says which and why); one inside a function
  stored in data, passed to a local variable, or returning a function
  (comparing functions would need function extensionality); a measure that
  uses no header parameter, definitions that call each other, a recursive
  call in the condition of an `if` whose branches call it too, a decrease
  that depends on an earlier recursive call's result (take the result
  apart and guard the call, or pass the bound in an argument), a measure
  with more than two parts, and a body that returns a function. A measure
  that isn't a `Nat` is `E-TYPE-MISMATCH`. A definition that never calls
  itself gets `L-DECREASING-UNUSED`.
- A recursive call written with a dot (`rest.total`) works when `auto`
  finds the proof; one that gives `[decreasing := …]` is written in prefix
  form.
- `decreasing` is a keyword.

## Opaque definitions

An **opaque** definition is checked like any other (its body against its
type, its termination, its effects) and runs like any other, but while other
declarations are checked it has a type and no body: no comparison, `byComputing`,
`match` or `rewrite` looks inside it (docs/proposals/opaque-definitions.md).
A call of it is compared with another call of it by the arguments, as a
function variable's would be. It's opaque *to the checker*, not private: the
body is in the source, and `f.unfold` states it. The checker's kernel
enforces it too, and it's part of the definition's hash.

```
opaque def generateLevel (depth: Nat): {Std.State Nat} Plan :=
  …

-- A declaration that needs the body says so after its type.
theorem generateLevelDepth ∀ (depth: Nat) (seed: Nat):
      (seeded seed (() => generateLevel depth)).level.depth = depth
    unfolding generateLevel
:=
  …

-- Or it rewrites with the generated equation.
theorem doubleTwo: double 2 = 4 := rewrite double.unfold then byComputing
```

- **`opaque def`**, with or without parameters, arms, effects or
  `decreasing`; `export opaque def` for an export. `opaque theorem` is
  refused (every theorem is already sealed, below), and so is
  `opaque instance` (an instance is used by taking it apart), each
  `E-PARSE`. Top level only: a local definition can't be `opaque`.
- **`unfolding f, g`** after the result type (and after `decreasing e`):
  within this declaration's body, `f` and `g` unfold as usual. Its type is
  still checked with every opaque definition hidden. Unfolding is
  transitive: unfolding `f` also unfolds what `f` unfolds, and, for
  definitions that call each other, `f`'s opaque group-mates. `:=` may start
  a line of its own after it, as after `decreasing`.
  - Allowed on `opaque def` and on `theorem`. On a plain `def` it's
    `E-UNFOLDING-TRANSPARENT` (a definition that always unfolds would carry
    the body to places where it's hidden: make it `opaque`, or rewrite with
    `f.unfold`); on an instance, `E-PARSE`; on a local definition, `E-PARSE`
    (a `match` or local definition in a body with `unfolding` unfolds what
    the body does).
  - Each name must be an opaque definition (`E-NOT-OPAQUE`), not a theorem
    (`E-UNFOLDING-THEOREM`, below), and not one checked together with this
    one, which has no body yet (`E-UNFOLDING-GROUP`).
  - Not with `decreasing` yet (`E-DECREASING`).
- **Theorems are sealed** (D3722): every `theorem`'s proof is sealed (not
  by `opaque`, but because a proof never computes while checking), and no
  declaration can unfold one, so nothing depends on how a lemma is proved,
  only on what it states; changing a proof can't break another one. A
  computation along a theorem's proof stays stuck: `J (y p => Nat) x
  (flipped h)` doesn't compute to `x`, even where `h` is `byComputing`.
  Naming a theorem in `unfolding` is `E-UNFOLDING-THEOREM`, and an error
  on a computation stuck on a theorem's proof (a `J` along it, a projection
  of it, a `match` on it) says the proof is sealed. A local `theorem` inside
  a body is sealed too. Running a program ignores all of this.
- **`f.unfold`**: every opaque `f` without an `unfolding` clause gets the
  theorem `f.unfold (x…): f x… = f.%body x…`, where `f.%body` is a copy of
  the body that computes when something looks inside it (a comparison, a
  `match`), and is otherwise shown by name, as is `f.unfold` itself. So
  `rewrite f.unfold then byComputing` proves `f 2 = 4`; a proof that needs to
  rewrite inside the body, or to compute through it inside arithmetic, says
  `unfolding f`. A definition with `decreasing` keeps the `f.unfold` that
  `decreasing` makes. One with an `unfolding` clause gets none, since its
  equation may not be well-typed with what it unfolds hidden (`opaque def
  start: Code unfolding Code := 0`: `start = 0` compares a `Code` with a
  `Nat`); naming it is `E-NO-UNFOLD-EQUATION`.
- `opaque` and `unfolding` are keywords.

Examples: `examples/accept/opaque-*.sw`, `examples/reject/opaque-*.sw`.

## Abstract types

(D3867, D3868; docs/proposals/abstract-types.md.) **`abstract type`** hides
a record's fields or a data type's constructors outside the type's
**home**: the namespace that declares it and the namespaces beneath it (in
the standard library, the type's own namespace, `Std.Bag`). Inside the home
it is an ordinary type. Outside, it is used only through the functions and
lemmas the home declares.

```
namespace Counts

abstract type Tally = { yes: Nat, no: Nat }

def Tally.empty: Tally := { yes = 0, no = 0 }
def Tally.yeses (tally: Tally): Nat := tally.yes
theorem Tally.yesesEmpty: Tally.empty.yeses = 0 := byComputing
```

- On a record, a data type or a `new type`; on a type synonym it's
  `E-PARSE` (a synonym has nothing to hide). `abstract` is a keyword only
  before `type`.
- **Hidden outside the home** (`E-ABSTRACT`): building a value from its
  fields or constructors, reading a field (`tally.yes`), updating one
  (`{ tally | yes = 0 }`), and taking one apart with `match`, a pattern
  (`let { yes, .. } := tally`) or `cases`. The message lists the type's
  functions, and says that if none fits, a function is missing from the
  home. So is a `T.ext` whose hypotheses name the fields, as the one
  generated for a record does (`a.yes = b.yes`): the home states its own
  with its functions if callers need one (`Bag.ext`, in counts).
- **Sealed functions** (D3868, compute on values, not on variables): every
  `def` in the home is opaque, and unfolds the home's earlier ones. Outside
  the home, naming one in `unfolding` or using its generated equations
  (`f.unfold`, `f.eqK`, `f.induct`) is `E-ABSTRACT`, so a proof about a
  variable uses the home's lemmas, and `byComputing` on a variable is
  stuck (`E-REFL`, whose notes list the lemmas). A **closed** equation (no
  variables) whose two sides compute to data still computes: `byComputing`
  proves `(count [True, False]).yeses = 1` and `[7].toBag.take 7 =
  Bag.empty` with a generated helper theorem that unfolds the sealed
  functions it reaches. An `[auto]` proof computes exactly the same
  (SW-7697): `Date.of "2026-12-25"`, with `[auto ok: problem text = None]`
  and `problem` sealed, checks outside the home, a text that computes to
  something else is `E-AUTO-FALSE`, and a variable's is stuck
  (`E-AUTO-STUCK`); so does a sealed `def fine (text: Text): Prop` of the
  home that computes to such an equation (on a variable, `E-AUTO-NONE`:
  nothing unfolds it). Data is constructors and literals all the way down;
  a proof field is skipped (any two proofs are equal), and a quotient's
  `Quot.mk` counts by its representative, which must be data too. A function
  anywhere else is refused, since comparing two would go under their
  binders. Two values equal as bags or maps but built in different orders
  can still differ by computing (their trees differ): compare those with
  `==`. Running a program ignores all of this.
- No derived `Eq`, `Show`, `Ord`, `Finite` or `Decide` instances: the home
  declares those it wants, with its own functions. So `abstract type ApiKey =
  new Text` is a wrapper whose contents can't be printed, compared or read
  by accident: a plain `new` type's `.value` is public and it prints as
  what it wraps; the abstract one is read only by the functions its home
  writes, and prints only if the home gives it a `Show`. Std's `Secret` is
  this pattern (`docs/guide/examples/secret.sw`). `==` and the order are
  a line each from a key that tells values apart: `instance
  Voter.instDecEq: DecEq Voter := DecEq.byKey (.value) Voter.ext` and
  `Ord.byKey (.value) Voter.ext` (`examples/accept/deceq-by-key.sw`).
- **Other declarations of the home** (SW-7679). A home may declare
  ordinary types and abilities beside its abstract types. They are as
  public as anywhere: built, read and matched outside, with their derived
  instances, and what their declarations generate (a derived `==`, an
  ability's result types) is not sealed. A `def` the home writes about
  them is sealed like its others, so other namespaces reason about it by
  the home's lemmas. An ordinary record with an abstract type in a field
  derives `==`, `Show` and `<` only from the instances the home declared
  for that type, and its field holds a value that is still abstract.
- The flag is in no content hash; it is in the namespace's interface, so a
  dependent is rechecked when it changes.

In the library, `Bag` is abstract (D3869): its counts are read with
`count`, `entries` or `toMap`, never its fields.

Examples: `examples/projects/accept/abstract-type`,
`examples/projects/accept/abstract-type-neighbours` (ordinary types and an
ability in the home), `examples/projects/accept/abstract-type-auto`,
`examples/projects/reject/abstract-type-*`.

## Generated equations

(SW-1035, SW-1067; docs/proposals/function-equations.md.) Every `def` with
arms gets a theorem for each arm: **`f.eqK`** for arm K, counting from 1 in
the order written (`f.eqK.or1`, `f.eqK.or2`, … for the alternatives of an
arm with or-patterns). Each says what a call of `f` on that arm's patterns is:

```
def kind: Nat → Nat
  | 3 => 1
  | 7 => 2
  | n => 0
```

gives `kind.eq1: kind 3 = 1`, `kind.eq2: kind 7 = 2` and `kind.eq3 (n: Nat)
(notArm1: n ≠ 3) (notArm2: n ≠ 7): kind n = 0`. An arm that an earlier arm
overlaps takes **a hypothesis for each overlap** (`notArmJ`, or `notListed:
c ∉ [...]` for characters), so the equation is true where the arm is the one
that runs. Text patterns take one `t ≠ "def"` for each earlier text (a
known text's are proved by `byDecision`); to prove something of every text,
decide each literal with `if h: t = "def"` and use the equation for the rest
(`examples/accept/text-patterns.sw`, `onlyDef`). They are ordinary theorems, proved by the compiler and checked by
the kernel: use them like any lemma, `rewrite kind.eq3 n h1 h2 then …`.

**Branches** (SW-1049). Below each arm, every way through the `if`s and
`match`es in tail position (through `let`s and local definitions, not into
arguments or `&&`/`||`) gets an equation of its own, named by the arm's and
one segment per split: `.ifTrue`/`.ifFalse` for an `if`, and for a `match`
the constructor of the alternative in lower case (`.some`, `.none`, `.cons`,
`.true`) where it is one constructor applied to variables, else `.altN`;
for a `let x <- e` line on an `Option` or `Result`, `.continues` (with `e =
Some x` or `e = Ok x`, the rest's own splits named below it) and `.stops`
(`e = None`, `e = Err err`), whatever the type; on another type (`List`, a
program's own monad) it doesn't split, those equations aren't made, and
`stitchwort doc` says why (an arm that starts with one keeps its `f.eq2` and
its case of `f.induct`; `examples/accept/function-induct-bind.sw`). A
`:=` body that isn't a `match` on its parameters has no arm equation, only
its branches, under `f.eq`: `gcd.eq.ifTrue`. Each branch takes the
hypothesis it was taken under:

```
def firstBig: List Nat → Option Big
  | [] => None
  | [x, ..rest] =>
    match big: Nat.leq 10 x with
      | True => Some { value = x, isBig = big }
      | False => firstBig rest

def countFresh: List Bool → Nat
  | [] => 0
  | [b, ..rest] => if fresh: b = False then 1 + countFresh rest else countFresh rest
```

gives `firstBig.eq2.true (x) (rest) (big: Nat.leq 10 x = True): firstBig
(Cons x rest) = Some { value = x, isBig = big }`, the step a proof can't
take by `rewrite`, `match` or `cases`, and `countFresh.eq2.ifFalse (b) (rest)
(notFresh: b = True): countFresh (Cons b rest) = countFresh rest`.

- **Hypotheses.** A `Bool` `if c` gives `h1: c = True` / `h1: c = False`
  (`h2`, … for later unnamed ones), as elaborated: `if 4 ≤ x` is a test of
  `Nat.leq 4 x`. `if h: p` gives `h: p` / `notH: ¬p`, except that the
  `else` of `p` = `b = True` (or `False`) is the other equation, `b = False`
  (D2186). A `match` on an expression gives its pattern's variables and `e =
  pattern`, named after the `match`'s equation (`match found: e`) or
  `isSome`, `isNone`, `isAlt2`; a catch-all takes `notAlt1`, … for the
  earlier alternatives it overlaps instead. A `match` on the arm's own
  variables puts its pattern in the left side: `takeFirst.eq2.cons (k) (x)
  (rest): takeFirst (Cons x rest) (Succ k) = Cons x (takeFirst rest k)`.
  So does one below a `match` on an expression, on a variable bound further
  up: in the left side for the definition's own variable (`repair.eq.some.succ
  (bits) (fewer) (b) (isSome: List.head [bits] = Some b): repair (Succ fewer)
  bits = Some (fewer + b)`), in the earlier alternative's pattern for one of
  its variables (`isSome: List.head name = Some 'x'`).
- **An overlapped arm's branches.** An arm after one that overlaps it is
  elaborated once for each case of the earlier arm's patterns; where a
  lifted `match` captures what a case binds, the arm has no equation of its
  own, but its branches do, stated in the arm's variables with the overlap
  hypothesis: `explode.eq3.some (depth) (left) (right) (notArm2: …) (inLeft)
  (isSome: explode (depth + 1) left = Some inLeft): explode depth (Pair left
  right) = Some (…)`.
- **Not generated** for a branch (`E-NO-EQUATION`, with the reason): one
  that computes on the proof of an `if`'s `else`. A `then` branch that
  computes on its proof gets its equation through the uniqueness of proofs:
  `Bool.uniqueEq` for an equation of `Bool`s or a comparison, `DecEq`'s for a
  decided equation, and `Prop.irrel` for any other condition
  (`examples/accept/equation-uses-relevant-proof.sw`). A branch that only
  passes the proof where nothing computes on it (as `Fin.ofNatLt n i h` does
  with `h`) needs none of these; a
  `match` on several expressions, an alternative with an or-pattern, and a
  `match` whose helper copies variables whose types mention what it
  matches.
- **Messages.** `E-MATCH-MOTIVE`, `E-REWRITE-MOTIVE` and `E-REFL` on a goal
  stuck on a `match` inside `f` note which of `f`'s equations state its steps.

- **Names are reserved.** `theorem f.eq2` is `E-DUPLICATE`, and a local
  definition can't be called `eq`, `eqK` or `induct` (`E-LOCAL-DEFINITION`).
  Adding or removing an arm renumbers the arms after it; a name that no
  longer exists is `E-UNKNOWN-NAME`, whose note says which equations `f` has.
- **Which ones are useful.** A transparent definition's call with constructors
  in its arguments computes in the goal already, so `rewrite f.eq2 then …` there
  is `E-REWRITE-NOTHING` and `byComputing` proves it. The equations that matter are
  those whose left side is **stuck**: an arm with overlap hypotheses (`kind
  n`, `n` a variable), a branch (stuck on its condition), and every equation
  of a `decreasing` or `opaque` definition.
- **Not generated.** An equation isn't made when it can't be stated or
  proved within bounds: a definition that performs abilities at the empty row,
  an arm with `()`, an arm whose right side is a `match` on its own variables
  (its alternatives' are), an overlapped arm whose body lifts a `match`, a
  statement more than ten times its arm's size (or a body over 65,536 nodes
  with its `let`s substituted, even where the branch stated would be
  smaller), an arm that more than 64 number hypotheses guard, or one that
  went over the kernel's step budget.
  Naming one is `E-NO-EQUATION` with the reason.
- **Where they are listed.** `stitchwort doc f` has an **Equations** section
  before the theorems: each statement with the line of its arm and, after it, `takes (x: Nat)
  (xs: List Nat)`: the leading parameters the statement leaves out, named and
  in the order a call passes them (SW-6250) (`[stuck]`
  marks the ones whose left side doesn't compute), then the equations that
  weren't generated and why; `--json` has `equations` with `total`, `shown`
  (`name`, `statement`, `parameters`, `line`, `file`, `stuck`), `skipped` (`name`,
  `reason`) and `command`. At most 16 are shown. `search` lists them like any
  theorem, after the written theorems of the same relation and place, with
  `"generated": true` in JSON (and `· generated` in the text). Hover on a
  definition shows the count and the first four of those that were made. A
  program's equations are made with it; std's and the core's on demand, when a
  proof names one or `search` or `doc` lists them.

**Functional induction, `f.induct`** (SW-1057). A recursive definition
(structural or `decreasing`) also gets an induction principle with **one case
for each of its equations** above, named after it (`f.eq2.ifTrue.ifFalse` is
case `eq2IfTrueIfFalse`): the equation's variables and hypotheses, then an
induction hypothesis `ih` (`ih1`, `ih2`, … for several) for each distinct
recursive call made on the way to the case, and the motive at the arm's
patterns and **the branch's right side**. So a case never rewrites with an equation: the motive
is given `f`'s result. The leading parameters that every recursive call passes
on unchanged come first, once, and aren't the motive's:

```
def countAbove (k: Nat): List Nat → Nat
  | [] => 0
  | [x, ..xs] => if Nat.leq k x then Succ (countAbove k xs) else countAbove k xs

theorem countAboveLe ∀ (k: Nat) (xs: List Nat): countAbove k xs ≤ List.length xs :=
  countAbove.induct k (xs result => result ≤ List.length xs)
    arithmetic                    -- eq1:        motive [] 0
    (x xs h ih => arithmetic)     -- eq2IfTrue:  … → motive (Cons x xs) (Succ (countAbove k xs))
    (x xs h ih => arithmetic)     -- eq2IfFalse: … → motive (Cons x xs) (countAbove k xs)
    xs
```

`countAbove.induct (k: Nat) (motive: List Nat → Nat → Prop) (eq1: motive []
0) (eq2IfTrue: (x: Nat) → (xs: List Nat) → (h1: k ≤ x) → (ih: motive xs
(countAbove k xs)) → motive (Cons x xs) (Succ (countAbove k xs))) (eq2IfFalse:
…): (x: List Nat) → motive x (countAbove k x)`. A proof by it needs no decrease
proofs, even for a `decreasing` definition: the generated one recurses on the
same measure with the definition's own. A statement that doesn't mention `f`
ignores the motive's last argument.

- **A call in a `match`'s scrutinee or an `if`'s condition** is made before
  the branch is chosen, so every case below it has its `ih`, first:
  `match count rest with | None => … | Some n => …` gives both cases `count
  rest = None` (or `= Some n`) and then `ih: motive rest (count rest)`, the
  call's result left as the call; `rewrite` with the premise turns it into
  `motive rest (Some n)`. The same call again in the right side (`| Some _ =>
  count rest`), or written twice (`f rest ++ f rest`), adds no second `ih`:
  a case never lists one statement twice (SW-5170, as Lean's `f.induct`;
  `examples/accept/function-induct-call-in-scrutinee.sw`). A condition or
  scrutinee call under a binder its arguments depend on adds none.
- **A `match` on several expressions** (`match hexDigitBits char,
  transmissionBits rest with`, SW-5171) gives each case its equation's
  premises: an alternative with a pattern takes `isAlt1: (hexDigitBits char,
  transmissionBits rest) = (Some bits, Some more)` (a `_` there is a variable,
  `fst` or `snd`), and one of catch-alls takes, for each earlier alternative,
  `notAlt1: ∀ bits more => hexDigitBits char = Some bits → transmissionBits
  rest ≠ Some more`; then the `ih` of a call among the expressions, as for one
  (`examples/accept/function-induct-scrutinee-only.sw`).
- **An inner call first.** `ack k (ack (Succ k) j)` gives the inner call's
  `ih` and then the outer's. A call under a binder whose arguments don't
  mention it (a thunk of `&&` or `||`) has its `ih` like any other.
- **A call inside a `match` that isn't in tail position** (SW-4262: `c &&
  (match step owed x with | None => False | Some still => stands still
  rest)`) has its `ih` under the alternative it is in: quantified over the
  alternative's variables, with its equation as a premise, `ih: (still: Nat)
  → step owed x = Some still → motive still rest (stands still rest)`. A
  nested pattern gives one premise per level (`o = Some value → (a: Nat) →
  (b: List Nat) → value = [a, ..b] → …`), a number literal `x = 7`, and a
  catch-all one `ih` for each constructor it covers (`ih1`, `ih2`, …); a
  catch-all of numbers has no premise. A `decreasing` definition's call
  keeps its decrease proof, carried along the premises, so the proof may
  use the `match h:`'s equation `h` or rely on the `match` having refined
  its variable (`[_, ..rest] => f rest [decreasing := arithmetic]`)
  (`examples/accept/function-induct-nontail-match.sw`). Local definitions
  that call each other aren't followed
  (`examples/reject/match-induct-nontail-cycle.sw`).
- **Not generated** (`E-NO-EQUATION` with the reason, and in `doc`'s list): a
  definition with a case whose equation isn't generated (above), or with an
  overlap hypothesis that a number or character `match` refines; one that
  calls itself with an argument that depends on a binder (a function given to
  `List.map`), or inside a `match` that isn't in tail position on an indexed
  family (`examples/reject/match-induct-nontail-indexed.sw`); one with a lifted
  `match` with a number literal above 64, or a
  nested pattern on an indexed type, or a catch-all whose earlier alternative
  differs from it only inside a field of a type parameter's type, at a type
  with variables (`Some None`, then `_`, on `Option (Option a)`); a mutual
  group. A lifted `match`'s
  catch-all alternative gets its case, taking the facts that the earlier
  alternatives didn't match (`compare x k ≠ Less`), as its equation does
  (`examples/accept/function-induct-catchall.sw`); so do number literals (`0`,
  `1`, then `_` with `x % 3 ≠ 0 → x % 3 ≠ 1`), nested patterns on types with
  several constructors (`Next after None` and `Next after (Some value)`), and
  an alternative after one it overlaps (`Some n` after `Some 0`, with `n ≠ 0`)
  (`examples/accept/function-induct-split.sw`). A definition that doesn't call itself has none
  (`E-UNKNOWN-NAME`, with a note). `theorem f.induct` beside `def f` is
  `E-DUPLICATE`.
- **Where.** Made with the equations (a program's eagerly, std's on demand);
  `doc f` lists it first in its Equations section; `search` marks it
  generated.

Examples: `examples/reject/function-equations-*.sw`,
`examples/accept/function-induct.sw`,
`crates/driver/tests/proofs/function_equations.rs`,
`crates/driver/tests/proofs/function_induct.rs`.

**`match induct (f args) with`** (SW-1058) is `f.induct` written as a `match`,
with the motive worked out from the goal. `induct` is a keyword only after
`match`, followed by the call:

```
theorem countAboveLe ∀ (k: Nat) (xs: List Nat): countAbove k xs ≤ List.length xs :=
  match induct (countAbove k xs) with
    | eq1 => arithmetic
    | eq2IfTrue x xs h ih => arithmetic
    | eq2IfFalse x xs h ih => arithmetic
```

- **The call** is `f` applied to its explicit arguments, written out: the
  fixed prefix (`k`) may be any terms; the arguments in the motive's places
  (`xs`) must be distinct variables of the context (`E-MATCH-MOTIVE`
  otherwise, saying to generalise them first). The goal must be a proposition.
- **The motive** is the goal with the call replaced by the motive's result and
  those variables by its other parameters. A variable in scope whose type
  mentions the call or one of those variables (and, in turn, one whose type
  mentions that one), including a hypothesis, is generalised as a `match` on an
  expression does: the motive takes it as a premise, each alternative sees it
  under its own name with its type refined to the case, and each `ih` takes it
  as a premise. `found` in `examples/accept/match-induct.sw` is one: the third
  alternative's `ih` is `firstBig rest = Some y → …`, and its body is `ih
  found`. A hole `?` shows these refined types
  (`examples/goals/match-induct.sw`).
- **An alternative** is `| case b1 b2 … => body`, named after a case of
  `f.induct` (the equation's name, `eq2IfTrue`). The names bind the case's
  variables, then its hypotheses, then its induction hypotheses, in
  `f.induct`'s order and all of them; `_` ignores one. A goal that is an
  implication isn't introduced by the names: the body is a function
  (`| eq1 => none => cases`). Alternatives come in any order.
- **Cases that share a proof** are one arm, `| eq2IfTrue x xs h ih | eq2IfFalse
  x xs h ih => body`, as an or-pattern's alternatives are (D3694): the body is
  checked once for each case, with that case's names and types, and every case
  binds the same names (`E-OR-PATTERN-BINDS` otherwise; `_` binds none). An
  error in the body says which case it is in ("this error is in the
  alternative `eq2IfFalse x xs h ih`"); the arm counts for each case it names
  (`examples/accept/match-induct-or-cases.sw`,
  `examples/reject/match-induct-or-case-error.sw`,
  `examples/reject/match-induct-or-case-binds.sw`).
- **The call by dot.** `match induct xs.f a with` is `match induct (f xs a)`,
  as the dot call `xs.f a` is `f xs a`. The receiver and the other arguments
  follow the call's rules above.
- **`with ?`** (`match induct (f args) with ?`, no alternatives) is a goal
  report listing each case of `f.induct` with the names its alternative binds,
  its hypotheses and its goal, in the form an or-pattern's hole uses
  (`examples/goals/match-induct-list-cases.sw`). The proof stays unfinished
  until the cases are written. The `?` stands for all the alternatives, so it
  takes no `|`.
- **Errors.** `E-INDUCT-CASE`: a name that isn't a case, two alternatives for a
  case, or the wrong number of names (each says the cases or the names
  expected). `E-NONEXHAUSTIVE`: a case without an alternative (the message lists
  the cases). `E-NO-INDUCT`: `f` has no `f.induct`, with the reason it wasn't
  made (the `E-NO-EQUATION` one, or that `f` doesn't call itself).
  `E-MATCH-MOTIVE`: the goal isn't a proposition, an argument isn't a
  variable, or the motive worked out doesn't give the goal back (the goal
  mentions the call where it can't be abstracted, as with a `match` on an
  expression); write `f.induct` out in that case.
- It is exactly `f.induct` applied to the prefix, the motive, the cases (the
  alternatives, each a function of its names and of the generalised
  variables), the variables, and the generalised variables, so the kernel
  checks it as it does the explicit form.

Examples: `examples/accept/match-induct.sw`, `examples/goals/match-induct.sw`,
`examples/reject/match-induct-*.sw`.

## Time functions

**`f.time`** (docs/proposals/cost-bounds.md, stage 2, SW-5564). Every pure
definition `f` has a time function: `f.time` takes `f`'s parameters and gives
the number of calls `f` makes on them, counting its own call. A call of a
definition costs 1 plus the calls its body makes on the path it takes:
arguments are counted (they are computed before the call), a `match` counts
only the branch taken, and a `let` counts its value once. The costs are what
the runtimes charge (D3873):

- Constructors, pattern matching, field access, literals, types and proofs
  cost nothing, and so does an argument passed for a proof parameter
  (`needsProof (double n) (Nat.leAddRight (double n) 1)` costs only the
  first `double n`): proofs are erased. The exception is an `Array`: building
  one from its list (`{ toList = xs }`, which `xs.toArray` does) and reading
  its list back (`array.toList`) copy the list, so each costs its length
  plus 1.
- A built-in that the kernel computes natively (the number operations:
  `+`, `*`, `/`, `%`, `==`, `<`, `≤`) counts as one call.
- **An `Array` operation costs what its native does** (SW-5892,
  docs/proposals/array-costs.md). The runtimes replace `Array.size`, `get`,
  `getOr`, `getLt`, `set`, `push`, `pop` and `replicate` with natives, so
  their `f.time` is a **trusted time** declared next to them in
  `std/Array/Array.sw` with `@[nativeTime "f"]`, not their list
  definition's: `size`, `get`, `getOr` and `getLt` cost 1 wherever the
  index is (`Array.getOr.time a 50 x = 1`, where the list definition would
  give 53), and `replicate count x` costs `count + 1`. A change (`set`,
  `push`, `pop`) costs 1 where it is the array's **last use**, and a copy,
  `array.size + 1`, anywhere else (D3949): the native changes the array in
  place when nothing else holds it and copies it otherwise. A last use is
  a fresh array (what a change, `replicate` or a constructor returns), or
  a parameter or `let` that nothing uses afterwards and no lambda
  captures; a read in the change's own later argument comes before it,
  since the runtime reads it before handing the array over, so
  `array.set i (array.getOr i 0 + 1)` is a last use. Uses in proofs and
  types don't count, and a field matched out
  of a record, or of a constructor (`a` in `Some a`), that the rest of
  the definition doesn't use counts as the value's (not in a recursive
  walk down a list or tree, where an element changed is a copy). A
  definition owns its parameters, so a caller that passes an array it
  uses again to a parameter the callee changes is charged the copy
  there, `size + 1`; for an array inside a constructor, the copy of that
  array when the value passed was made with that constructor, and
  nothing otherwise (a `None` for `Some a`), as the runtime copies
  (`examples/accept/time-array-copy-in-option.sw`). A lambda's parameter
  is owned when the function calling it hands that argument over at its
  last use, as `foldLeft` does
  its accumulator, so `xs.foldLeft counts (acc x => acc.set x 1)` costs 1
  per element. Each change's verdict and its reason (fresh, last use, used
  later, captured, a field of a record still in use, a constant, an
  unknown callback) come from `crates/elab/src/consume.rs`
  (`examples/accept/time-array-last-use.sw`). A named function passed on
  (`xs.foldLeft counts bump`) counts as its lambda `x => bump x`: where the
  function it is passed to isn't known to hand the array over, each call
  is charged the copy. The whole-array operations (`map`, `foldLeft`,
  `tabulate`, …) are derived from their definitions as usual. A trusted
  time is checked by the cost audit, not proved, and only the standard
  library may declare one, for a definition the runtimes replace
  (`E-ATTRIBUTE` elsewhere): a program's own times are derived, or
  declared with a proof by `@[time]` (below). On `--js` an array is a
  version array, where reading or changing an *older* version costs the
  number of changes made since; the trusted times are the machine's and
  native code's (`examples/accept/time-array-natives.sw`).
- An `if` is a branch on its test, as a `match` on a `Bool` is: it costs
  its test plus the branch taken, and the `if` itself nothing. A comparison
  costs what computing it does, so `if n < 3 then a else b` is 1 (the native
  `Nat.leq`) plus the branch, and `n == 0` is 1 (`Nat.equal`). The same
  holds for `if h: p`, `!=` and `not`: the glue that turns a decision into
  a branch (`Bool.ifThenElse`, `Decidable.elim`, `Decidable.holds`,
  `Bool.not`, and a decision procedure that builds its decision without a
  `match`, such as `Nat.decLessThan`) is compiled away. A decision procedure
  with a `match` (`Bool.decEq`) is a call.
- A constant (a definition with no parameters) is computed once, when the
  program first needs it, and kept: a use of one costs nothing, and
  computing it is outside every `f.time`.
- A `decreasing` definition counts one call per step, as it runs; the
  measure costs nothing.

```
def revNaive: List a → List a
  | [] => []
  | [x, ..xs] => List.append (revNaive xs) [x]

test "revNaive" := revNaive.time [1, 2, 3] == 10

theorem appendTimeIs ∀ (xs ys: List a): List.append.time xs ys = xs.length + 1 := match xs with
  | [] => byComputing
  | [x, ..rest] => arithmetic [appendTimeIs rest ys]
```

- `f.time` is an ordinary definition, made the first time something names
  it (as `f.time` or a field of `f`) and kept: a program that names none
  pays nothing. It recurses where `f` does, so it is proved about with
  induction as `f` is. Naming it makes the time functions of what `f`
  calls too (`revNaive.time` uses `List.append.time`).
- A bound is an ordinary theorem about it, exact (`= xs.length + 1`) or not
  (`≤`); a public bound hides its constants with `O`, below.
- The count is calls, not seconds: it bounds running time up to the work
  one call does. `Text.append` is still counted by its definition (a walk of
  the left text) rather than what the runtime charges, until the text
  natives get trusted times as `Array`'s have (SW-5566).
- **A function parameter** `f` gets a cost parameter, `fTime`, after all
  the original ones (stage 3): it takes `f`'s arguments and gives what one
  call of `f` costs, so a call `f x` costs `fTime x`. `twice (f: Nat → Nat)
  (n: Nat) := f (f n)` has `twice.time f n fTime = fTime n + fTime (f n) + 1`,
  and `List.map.time xs f fTime` is `(xs.map fTime).sum + xs.length + 1`
  (`List.mapTimeIs`). Where `f.time` passes a lambda on, its cost is a lambda
  returning the lambda's body's cost; where it passes its own `f`, `fTime`.
- **A local definition** has a time function named as it is from outside
  ([Local definitions](#local-definitions)), `f.go.time` (`f.go.inner.time`
  for one inside `go`), taking what `f.go` takes: the outer variables `go`
  uses, then its own parameters (SW-5956). The owner's `f.time` calls it,
  so a bound on `f.time` uses one on `f.go.time`
  (`examples/accept/time-local-definition.sw`):

  ```
  def weighted (weight: Nat) (xs: List Nat): Nat :=
    def go (total: Nat): (rest: List Nat) → Nat
      | [] => total
      | [x, ..rest] => go (total + x * weight) rest
    go 0 xs

  theorem goTime ∀ (weight total: Nat) (rest: List Nat): weighted.go.time weight total rest = 3 * rest.length + 1 :=
    match rest with
      | [] => byComputing
      | [x, ..rest] => arithmetic [goTime weight (total + x * weight) rest]
  ```
- **A dictionary's methods** (`[auto ord: Ord k]`, then `Ord.compare x y`
  or `ord.compare x y`; `acc + f x` in a definition generic over `Add`) get
  a cost parameter each, named after the method (`compareTime: k → k →
  Nat`, `addTime`), after the function parameters' (SW-5596). Only the
  methods the definition calls, or passes the dictionary on to a definition
  that calls, get one. A call `Ord.compare x y` costs 1 (the method) plus
  `compareTime x y`. At a known instance the caller passes the instance's
  method's own time, so `List.sortOn.time xs key keyTime Nat.compare.time`,
  and a definition that sorts `Nat`s, or a type with a derived `Ord`, has no
  cost parameter for it. `List.sumBy.time xs f fTime addTime` is the same
  with `Add`.
- **`M.cost`: a method's cost at an instance** (SW-5820, D3938). For an
  interface's method `M`, `M.cost` is what one call of the instance's
  method costs, without the 1 for the call of `M` itself: the cost a
  caller passes at a known instance, as above. So `Ord.compare.cost` is
  the comparison cost to give `Set.contains.time`, `Set.fromList.time` and
  the like, whatever the key type. Its type is the method's with `Nat` for
  the result (`k → k → Nat`), and the instance is found as for a call of
  `M`: from its arguments (`Ord.compare.cost a b` with `a b: Spot`) or from
  the type expected (`Set.contains.time set at Ord.compare.cost`, `def
  spotCost: Spot → Spot → Nat := Ord.compare.cost`). It stands for the
  very term the derivation passes, so no definition has to agree with it
  by computing: for `Int` it is `Int.compare.time`; for a record with a
  derived order, the generated comparison's time (which has no name of its
  own in source), with a type parameter's cost filled in from its
  instance; for a pair or a list, `Pair.compareWith.time` or
  `List.compareLex.time` with the parts' comparisons and costs; for an
  instance declared by hand with `Ord.fromCompare`, its comparison's time
  (`Hand.cmp.time`); for one built by `Ord.byKey` from a key (a lambda
  `((h: Hand) => h.n)` or a named function), the key's calls and the keys'
  comparison, so a definition that looks such a key up has a `.time` too
  (`examples/accept/time-bykey-lambda.sw`). Any interface's method has one (`Add.add.cost` at
  `Nat` is 1, `Show.toText.cost` at `Nat` is `Nat.toText.time`). Goals
  show the term it stands for. It is `E-NO-TIME`, with the reason, where
  the cost isn't known or can't be stated: where the instance is a
  parameter (`[auto ord: Ord k]`), or is built from one (`List k`): take
  `compareTime` as a parameter there, as std's lemmas do. A cost the
  kernel can't check is `E-NO-TIME` on the name. Where nothing says which type is meant it
  is `E-CANNOT-INFER`, as it always is for a method that takes no
  arguments (`Add.zero.cost`); a type with no instance is
  `E-INSTANCE-NONE`; and `f.cost` for a function that isn't a method is
  `E-UNKNOWN-FIELD`, with a note pointing at `f.time`. The time functions
  the cost needs are made as `f.time`'s are, on demand, in the namespace
  that names it. Nothing new is hashed: a statement that uses it has the
  hash of the term it stands for, and changes when the comparison does
  (`examples/accept/method-cost.sw`, `examples/reject/method-cost-*.sw`).
  In the body of a `decreasing` or `{Partial}` definition, a `M.cost`
  whose time functions nothing earlier made is `E-NO-TIME` ("isn't made
  yet"); name it in the statement, or in a theorem or a plain definition
  first.
- **A partly applied function** (`Nat.add n`, a definition given fewer
  arguments than it has parameters) builds a closure and calls nothing: it
  costs its arguments, once, where it is built (SW-5726). So an instance
  with parameters has a time: its dictionary is a record of partly applied
  functions, built by one call (`Pair.instOrd`; a derived instance's
  generated definition is free, like any helper), and each method call
  then costs the function's time on all its arguments. The same holds
  where one is passed as a function: `xs.map (Nat.add (f n))` costs
  `f.time n` once, where it is passed, and each call the callee makes
  costs `Nat.add`'s only. A method given only its dictionary (`Ord.compare`
  passed as a function, as `Pair.instOrd` does) costs 1 where it is passed,
  for taking the field out, and each call costs what the field does. A
  closure kept in data and called from there still has no known cost.
- **An effect-polymorphic definition** (`List.map`, whose `f` may perform
  abilities) is timed in a pure use, as the runtimes run it: its row is the
  empty one, and the row's plumbing (`bindIn`, `doneIn` and the like, which
  the runtimes specialise away) is no call. Where a runtime can't specialise
  a definition (`crates/rt/src/specialise.rs`, `empty_body`), it runs the
  generic code, which makes a constant factor more calls: `O` bounds still
  hold, but exact counts are those of the specialised code.
- **A function value** as the result takes the function's parameters too,
  after the definition's own and before the cost parameters (the order is:
  own parameters, the function value's, function costs, method costs):
  `def sumReversed:
  List Nat → Nat := sumAll ∘ reverseAll` has `sumReversed.time xs`, and
  `def addTo (n: Nat): Nat → Nat := compose …` has `addTo.time n x`. It is
  the time of `body x`: a constant (no parameters of its own) isn't a call,
  so `sumReversed.time xs` is `∘`'s call, `Function.compose.time`, which is
  1 plus `reverseAll.time xs` plus `sumAll.time (reverseAll xs)`. A
  definition whose body is a lambda (`def addTo (n: Nat): Nat → Nat := k =>
  k + n`) has the lambda's parameter among its own, so its call counts 1.
  A named function passed where a function is taken (`∘`'s two) costs what
  a call of it does, as below. A call of a function value with all its
  arguments, own and the value's (`sumReversed xs`, `addTo n x`), costs its
  time on them, so `def solve (xs: List Nat): Nat := sumReversed xs + 1`
  has `solve.time`; the constant's value is computed once, as the runtimes
  do, and isn't charged where it is used. Passed as a function
  (`xss.map sumReversed`, `xs.foldLeft 0 addTo`), it costs the same per
  call. A call given only some of them (`addTo n` on its own, which the
  runtimes compute once and then call the closure) has no known cost
  (`E-NO-TIME`).
- **A function that can only fail** (D3880, SW-5605): a definition whose
  row has only abilities whose every operation returns `Empty` (`{Fail}`,
  `{Abort}`) is timed up to its first failure, since no handler can resume
  it. At a call that may fail, `f.time` follows the callee's outcome, as
  `Fail.toOption` would read it: if it failed, nothing after it is counted;
  if it finished, the rest is counted with its value. `Fail.fail msg` costs
  one call plus building `msg` (an argument, built whether or not anything
  fails). A handler's own work is outside: `f.time` counts `f`'s calls up to
  the failure, whoever handles it. So `parseIds.time` is linear in the input
  for valid and invalid inputs alike, and `[0, 5, 0].map small` (failing at
  `5`) costs no more than `[0, 5]`. Sequencing at such a row (`Effect.bind`,
  what the runtimes run there, as it isn't specialised away) is a bounded
  amount of work per call and counts as none, so counts at this row are
  right up to a constant factor. An effect-polymorphic definition called at
  such a row (`input.lines.map (line => … .orFail …)`) is charged by its
  time there, **`f.failTime`**, which keeps the row parameter and stops at
  the first failure as above (`List.map.failTime xs f fTime`; at the empty
  row it equals `f.time`). A definition passed as a function
  (`chars.map Color.fromLetter`, `sumBy distanceTo.uncurry`) costs what a
  call of it does, as the lambda `x => Color.fromLetter x` would.
- `E-NO-TIME` (with the reason) for a theorem, a definition that returns a
  function that takes a function or performs an ability that may resume
  (one with an operation that returns a value, `{IO}`, `{State s}`), or
  calls a function that isn't its parameter (one taken from data or a
  record), or a method of a dictionary that is neither its parameter nor a
  known instance (a superclass taken from one, `ord.eq`), or computes with
  a quotient without a declared time (below).

### Declared times: `@[time]`

A definition that computes with a quotient has no derived time: `Map`'s
operations lift a function over the map's tree with `Quot.lift`, and the
runtime holds whichever tree the map was built as, so how many calls an
operation makes isn't a function of the map (`E-NO-TIME`, "computes with a
quotient"). Its time is **declared** instead: a bound in what every
representative shares (a map's size and entries), with a theorem marked
`@[time "f"]` that proves it on every representative (SW-5607,
docs/proposals/aoc-2026-bounds.md §3.4):

```
def Map.toListTime (m: Map k v [ord := o]): Nat := 2 * m.size + 5

@[time "Map.toList"]
theorem Map.toListTimeBound ∀ (m: Map k v [ord := o]) (r: Map.Raw k v [ord := o]) (same: m.raw = Quot.mk r):
    1 + (Map.raw.time m + Map.Raw.toList.time r) ≤ Map.toListTime m := …
```

- The statement is fixed: `f`'s parameters and cost parameters (as
  `f.time` would take them), then for the one `Quot.lift f' h q` its body
  computes with, a representative `r` and `same: q = Quot.mk r`, then the
  time derived from `f`'s body with `f'` applied to `r`, `≤`, the declared
  function on the same parameters. The elaborator makes that statement and
  compares it with the theorem's, up to computation; any other statement
  is `E-TIME-BOUND`, whose label shows the one wanted. So a declared time
  exists only with its proof, and nothing about it is trusted.
- Once declared, `f.time` is that function: callers' times are derived
  through it (`Bag.add.time` through `Map.insertWith.time`), and theorems
  about them are bounds, not exact counts. The cost audit checks that the
  calls counted are at most the time claimed.
- The theorem is written where `f` is (its namespace, or its file in the
  library), so the time is in scope wherever `f` is. A body may lift over one
  quotient, outside every `match`, `let` and lambda; `Quot.mk` costs its
  argument, and `Quot.ind` and `Quot.sound` are proofs.
- Std declares five times, all in `std/Map/Map.sw`: `Map.toList.time`
  (`2 * m.size + 5`), `Map.size.time` (5), and the three walks down a
  tree, `Map.get.time`, `Map.insert.time` and `Map.insertWith.time`. A walk
  costs, per level of the tree (`Map.levels`: at most `3 * log2 (size + 1) +
  3` of them, since every tree is balanced), the largest cost of comparing
  the key with one of the map's keys (`Map.maxCost`; for `insertWith`, plus
  combining the values), and a constant: 2 for `get`, 35 for an insertion
  with its rebalancing. Each has a closed form under a bound on the
  comparison, `Map.getTimeAtMost`, `Map.insertTimeAtMost`,
  `Map.insertWithTimeAtMost`: `(3 * log2 (m.size + 1) + 3) * (bound + c) +
  d`. `Map.contains`, `Set` and `Bag` have no lift of their own, so their
  times are derived through these. `Set/Time.sw`: `Set.containsTimeAtMost`
  and `Set.insertTimeAtMost` (O(log n)), `Set.fromListTimeAtMost` (O(n log
  d) for d distinct items) and `Set.fromListTimeAtMostLength` (O(n log n)),
  with the `O` forms `Set.containsTimeBound`, `Set.insertTimeBound` and
  `Set.fromListTimeBound`. `Bag/Time.sw`: `Bag.entriesTimeBound` (O(d)),
  `Bag.addTimeAtMost` (O(log d)), and `Bag.fromListTimeAtMost` and
  `Bag.fromListTimeBound` (O(n log d)). The operations still without a time
  are listed in docs/proposals/map-set-times.md §5.
- **A bound on a comparison** is what those lemmas take (`cheap: ∀ (kk: k)
  => compareTime key kk ≤ bound`). For `Nat` keys the cost is
  `Nat.compare.time` (`Nat.compareTimeAtMost`, at most 3). For any key
  type, `Ord.compare.cost` names it ([Time functions](#time-functions),
  "`M.cost`"). For a record with a derived order the cost is the generated
  comparison's, which has no name of its own; before `Ord.compare.cost`
  the way to state it was a definition with the same body, which agrees
  with it by computing:

  ```
  type Spot = { x: Int, y: Int }

  def spotCost (a b: Spot): Nat :=
    Int.compare.time a.x b.x + Int.compare.time a.y b.y
      + Std.Ordering.andThen.time (a.x.compare b.x) (a.y.compare b.y) + 2

  theorem hasSpotAtMost ∀ (set: Set Spot) (at: Spot) (bound: Nat) (cheap: ∀ (kk: Spot) => spotCost at kk ≤ bound):
      Set.contains.time set at spotCost ≤ (3 * Nat.log2 (set.size + 1) + 3) * (bound + 2) + 7 :=
    Set.containsTimeAtMost set at spotCost bound cheap
  ```

  A definition that looks a `Spot` up has that cost in its own time (`def
  has (set: Set Spot) (at: Spot): Bool := at ∈ set` has `has.time set at`,
  bounded by the lemma above with `arithmetic`). A key type whose instance
  takes parameters (a pair, a list, a record with a type parameter) works
  the same way: building its dictionary is one call per instance with a
  name (`Pair.instOrd`; a derived instance's is free), and the comparison's
  cost is the instance's comparison's time: `Pair.compareWith.time` for a
  pair and `List.compareLex.time` for a list, with the parts' comparisons
  and then their costs as arguments.
- **Bounds on those comparisons** are in `std/Ord/Time.sw`.
  `Int.compareTimeAtMost` is at most 4. `Pair.compareWithTimeIs` is exact
  (both parts' costs plus 2: the second part is compared even when the
  first decides), and `Pair.compareWithTimeAtMost` is `boundA + boundB + 2`
  under bounds on the parts, with `Pair.compareIntsTimeAtMost` (10) and
  `Pair.compareNatsTimeAtMost` (8) for the common keys.
  `List.compareLexTimeAtMost` is `Nat.min xs.length ys.length * (bound + 2)
  + 1` (`List.compareLexTimeAtMostProduct`: `(shorter + 1) * (bound + 2)`):
  a list comparison walks to the end of the shorter list, past the first
  difference. Each takes its pairs or lists last, so given all but the
  last it is the `cheap` of a `Set` or `Map` lemma. The cost function can
  be left as `_`: `cheap`'s type, `∀ (kk: k) => compareTime key kk ≤
  bound`, says what it is where the key is a variable (`at` here), as the
  function of both keys (`p q => Pair.compareWith.time Int.compare
  Int.compare p q Int.compare.time Int.compare.time`). Where the key is
  another expression (`(x, y)`, or a `let`'s name, which stands for its
  value), write the function out:

  ```
  def hasPoint (set: Set (Int, Int)) (at: (Int, Int)): Bool := at ∈ set

  theorem hasPointAtMost ∀ (set: Set (Int, Int)) (at: (Int, Int)):
      hasPoint.time set at ≤ 36 * Nat.log2 (set.size + 1) + 49 :=
    arithmetic [Set.containsTimeAtMost set at _ 10 (Pair.compareIntsTimeAtMost at)]
  ```
- A definition whose body is a function value (`def f: A → B := …`, no
  parameters for `A`) can't have a declared time: write its parameters.

### Lemmas about `{Fail}` computations

A lemma about `f.failTime` of a function that really fails needs no special
care: state it about the concrete definition and the elaborator reads the
row off `f`'s type. Here the std lemma `List.mapFailTimeLe` (a map up to its
first failure costs at most what the pure map does) is used at `small`:

```
import Std (Fail, List, Nat)

def small (n: Nat): {Fail} Nat := if n < 3 then n else Fail.fail "too big"

theorem mapSmallAtMost ∀ (xs: List Nat):
    List.map.failTime xs small (n => small.time n)
      ≤ xs.sumBy (n => small.time n) + xs.length + 1 :=
  List.mapFailTimeLe xs small (n => small.time n)
```

A lemma that holds for every computation that can only fail is stated about
`Effect.Comp op res b` (a computation whose operations are `op` and whose
answer to operation `o` has type `res o`), with `[op: Type]` and `[res: op →
Type]` as implicit parameters, so it covers `{Fail}`, `{Abort}` and the
others at once. These are written in std, in `crates/elab/src/std/List/Time.sw`
(`List.mapFailTimeLe`, `List.mapFailTimeAtMost`), and a program uses them as
above rather than restating them: the row, `Effect.Effects.Ops op res`, is
internal to std (`E-STD-INTERNAL` where a program names it).

- **`f.failTime` takes the same implicit arguments as `f`** (for
  `List.map.failTime`: `[a: Type] [e: Effect.Effects] [div: Effect.Divergence]
  [b: Type]`, then `xs f fTime`), but they don't show at a call. `e` is the
  row of the function it is given, and `div` its divergence; in a std lemma
  over `Comp op res`, `e` is `Ops op res`, given as `[e := Effect.Effects.Ops
  op res]` (an implicit argument given by name with `[name := …]`, as
  std's `List/Time.sw` does).
- **When the elaborator can't infer them it silently picks the empty row**,
  `Total`, and `b := Comp op res Nat` (it takes `f`'s result type, `Comp op
  res Nat`, for the plain value `b`). Nothing is reported where it is
  written; the statement means something else and the error appears where it
  is used. A program that states `List.map.failTime xs f fTime` over a generic
  `f: Nat → Effect.Comp op res Nat` and proves it with `List.mapFailTimeLe xs
  f fTime` gets `E-TYPE-MISMATCH`, "the two types differ only in arguments the
  compiler fills in": the expected type shows `List.map.failTime [Nat]
  [Empty] [Total] [Comp op res Nat] xs f fTime` and the lemma's
  `List.map.failTime [Nat] [Ops op res] [Total] [Nat] xs f fTime`. If the
  brackets in such a mismatch differ, an implicit argument of `failTime` was
  not inferred. Pass the lemma from std rather than restating it, or, for a
  concrete function, keep `f` as the definition's own name (so its type gives
  the row) as in the example above. In std, write `[e := Effect.Effects.Ops
  op res]` on every `failTime` in the statement and the proof, as
  `List.mapFailTimeLe` does.

To read what a time function does before writing a lemma about it, print its
term: `stitchwort dev term --std List.map.failTime` (add `--type` for the
implicit arguments' names above, `--full` for the arms of its `match`es).
For a project's definition, name it in full with `--project DIR` instead of
`--std` (`docs/testing.md`, `dev term`). It loads the library or namespace
without the check cache, so each run takes 20-30 s for a std time function
(26 s for `List.map.failTime`, 2 Dec 2026, under load); use it to read one
derived function, not in a loop.

### Time bounds: `O`

**`f.time ∈ O(g) where n := …`** (D3876, stage 3) states a bound with its
constants hidden: `f.time` is at most a constant times `g + 1`, on every
input (D3906, D3907). In full, some `c` and `d` make `f.time args ≤ c * g +
d` for every argument, which is the same thing (`Cost.iffOneConstant`).
Each size named after `where` stands for its expression in `g`:

```
import Std (List, Nat, Cost)
import Std.Cost (O)

theorem reverseLinear: List.reverse.time ∈ O (n) where n := xs.length :=
  Cost.ofLe _ _ 1 2 (xs => arithmetic [reverseTimeIs xs])
```

- The sizes are written in `f.time`'s parameters, by the names its
  definition gives them (`xs` here; a definition with arms names them in its
  type, `def revNaive: (xs: List a) → List a`, and so does one written
  point-free, whose time function takes the arguments of the function it
  evaluates to: `def solvePart2: (program: Program) → Nat := solvePart1 ∘
  furthestFirst` gives `solvePart2.time ∈ O (n * log2 n) where n :=
  program.length`; with the type `Program → Nat` the parameter has no name,
  and a size that mentions one is `E-UNKNOWN-NAME`, with a note saying to
  name it there). Several sizes are one bound
  in all of them: `len2.time ∈ O (n + m) where n := xs.length, m :=
  ys.length`. A `where` that names one of the parameters fixes it instead:
  `List.map.time ∈ O (n) where n := xs.length, fTime := x => k` bounds a
  map whose function costs `k` a call, for any `k` the theorem takes.
- It elaborates to `Cost.O g t` (std `Std.Cost`), where `t` and `g` are
  functions of the arguments (nested as pairs when there are several, each
  bound back to its name by a `let`) and `g` is the bound with the sizes'
  `let`s: `O (xs => let n := xs.length; n) (xs => List.reverse.time xs)`,
  which computes to `∃ (c d: Nat) => ∀ (x: List a) => List.reverse.time x ≤
  c * x.length + d`. A leading implicit parameter of `f.time` (a list's
  element type) is a parameter of the theorem, outside the constants.
- A leading `auto` parameter of `f.time` is a parameter of the theorem in
  the same way, so a bound on a function that takes an interface holds for
  every instance, and none is searched for at the statement. With `def
  distinct [auto ord: Ord k] (xs: List k): Nat := xs.toSet.size`, whose
  time function is `distinct.time [k: Type] [auto ord: Ord k] (xs: List k)
  (compareTime: k → k → Nat)`, the theorem `distinctBound ∀ (c: Nat):
  distinct.time ∈ O (n * Nat.log2 n) where n := xs.length, compareTime := a
  b => c` states `∀ (c: Nat) [k: Type] [auto ord: Ord k] => Cost.O (xs =>
  let n := xs.length; n * Nat.log2 n) (xs => distinct.time xs (a b =>
  c))`. A use at one key type finds the instance as any `auto` argument is
  found: `distinctBound 3` where a bound on lists of `Nat` is expected.
  Implicit and `auto` parameters may come in any order before the first
  explicit one; either kind after an explicit parameter is `E-COST-BOUND`
  (`examples/accept/time-bound-auto-parameter.sw`,
  `examples/reject/time-bound-auto-after-explicit.sw`).
- **`x costs ≤ e`** after `where` says what a call of `x` costs, where `x`
  is a function `f` takes or a method of an interface it takes: at most
  `e`, on every argument (D3934). It is about `f.time`'s cost parameter
  `xTime` (`compareTime` for `compare`, `fTime` for an argument `f`), and
  the statement takes that parameter and the fact about it before `Cost.O`:
  `distinctBound ∀ (c: Nat): distinct.time ∈ O (n * Nat.log2 n) where n :=
  xs.length, compare costs ≤ c` states `∀ (c: Nat) [k: Type] [auto ord: Ord
  k] (compareTime: k → k → Nat) (_: ∀ (a b: k) => compareTime a b ≤ c) =>
  Cost.O (xs => let n := xs.length; n * Nat.log2 n) (xs => distinct.time xs
  compareTime)`. Read aloud: "`distinct`'s time is in O of n log n, where n
  is the list's length and `compare` costs at most c". Several costs are
  taken in the order written, each cost function then its fact. A proof
  takes them first, `compareTime cheap => Cost.ofLe _ _ …`, and a use gives
  its comparison's cost and the lemma that bounds it: `distinctBound 3
  Nat.compare.time Nat.compareTimeAtMost`. `e` is a `Nat` read outside
  `f.time`'s arguments, a literal or a parameter of the theorem (`∀ (c:
  Nat)`), so it is one number for every call: `compare costs ≤ xs.length`
  is `E-UNKNOWN-NAME`, with a note (a cost that depends on the arguments,
  such as comparing two `Text` keys, is stated with the function's
  `…AtMost` lemma), and so is a `c` the theorem doesn't take. `costs` is a
  word only here; after it comes `≤` (or `<=`), anything else is
  `E-PARSE`. A cost for something `f` never calls (the note lists the
  costs it has), a parameter `xTime` that isn't a function to `Nat`, and a
  cost stated twice (bounded and fixed with `xTime := …`, or bounded
  twice) are `E-COST-BOUND`. Prefer it to fixing the parameter, `xTime := a
  b => c`, which says "exactly `c`" and so covers no real comparison;
  fixing stays for bounding a function at one value of an argument that
  isn't a cost. Std's `Set.fromListTimeBound` is stated this way
  (`examples/accept/time-bound-costs.sw`,
  `examples/reject/time-bound-costs-*.sw`).
- A cost parameter left open, neither bounded, fixed, nor mentioned in the
  bound or a size, is the warning `W-COST-UNBOUNDED`: "this bound must
  hold whatever `compare` costs". The statement elaborates (the cost
  function joins the arguments the bound ranges over) but claims the bound
  for a `compare` of any cost, which is only true of a function that never
  calls it. A bound that mentions the cost, `List.map.time ∈ O (xs.sumBy
  fTime + n) where n := xs.length`, gets no warning
  (`examples/accept/time-bound-costs-unbounded.sw`).
- Prove one from an explicit bound with `Cost.ofLe g t c d (args => …)`
  (`_ _` for `g` and `t`), and combine them without unfolding:
  `Cost.trans` (inclusion), `Cost.ofPointwise` and `Cost.linearInSquare`
  (`O(n) ⊆ O(n * n)`), `Cost.const` (`O(1)` is in every `O`), `Cost.add`,
  `Cost.addSum` and `Cost.addMax` (sums), `Cost.scale` and `Cost.unscale`
  (constant factors), `Cost.mono` (a smaller function), `Cost.compose` and
  `Cost.comp` (a size map, and a monotone bound such as `Nat.log2` by
  `Nat.log2Mono`). `n * n.log2` reads as "n log n" (`Nat.log2`, rounded
  down).
- The `+ 1` is hidden in the notation, and it matters in three places.
  Where `g` is at least 1 from some size on, the bound gives the textbook
  statement, "at most a constant times `g` for all large enough inputs"
  (`Cost.threshold`; `Cost.ofThreshold` is the way back for functions of
  one number). It is stricter than the textbook on small inputs and in
  several sizes: `O (n * m)` promises a constant cost wherever `m = 0`, so
  a cost that stays when a size is 0 is written out, `O (n * (log2 d +
  1))`. And products need it: `Cost.mul` is `O(f) * O(g) ⊆ O((f + 1) * (g
  + 1))` (`Cost.mulPositive` gives `O(f * g)` for bounds that are never
  0), and a loop is `Cost.times` (`u` steps in `O(g)` are in `O(u * (g +
  1))`) or `Cost.sumBy` (a step per item: the sum of `g` over the items,
  plus their number).
- Underneath is the strict relation `Cost.Dominates g t`, `∃ c, ∀ x, t x ≤
  c * g x`, with `Cost.O g t ↔ Cost.Dominates (x => g x + 1) t`
  (`Cost.iffDominates`). Its rules have no `+ 1`: `Cost.dominatesRefl`,
  `dominatesTrans`, `dominatesAdd`, `dominatesAddSum`, `dominatesCompose`,
  `dominatesMul` (the product), `dominatesTimes` and `dominatesSumBy` (the
  loop), and `Cost.ofDominates` returns to `O`.
- `O` is an ordinary name: the statement form needs std's `Cost.O` in
  scope, as `O` (`import Std.Cost (O)`) or `Cost.O`. Products are `*`
  (`·` is refused, as everywhere, and `n ^ 2` isn't an operator), and the
  formatter writes `O (n * n)`, as any call with a bracketed argument.
- Hover on `f` and `stitchwort doc f` show each proved bound as one line,
  with the parameters a `where` fixes after `with`: "time O(n * n), n =
  xs.length, proved", "time O(n), n = xs.length, with fTime = x => k,
  proved". A bound under the theorem's own parameters (`∀ (k: Nat)`) is
  shown too, naming them as the theorem does. The costs a `where` bounds
  come after `when`: "time O(n * n.log2), n = xs.length, when compare costs
  ≤ c, proved".
- `where` after a statement that isn't `… ∈ …` is `E-PARSE`; one whose bound
  isn't `O(…)`, a bound on something that isn't a function to `Nat`, one
  with an implicit or `auto` parameter after an explicit one, or one whose
  later parameters' types mention earlier ones, is `E-COST-BOUND`. The
  formatter prints a size and a cost as written, in the order written. The self-hosted formatter (`tools/fmt`) refuses a file with
  `where` after a statement, sizes or costs: it is outside its slices.

Examples: `examples/projects/accept/cost-pilot`; the audit that checks each
time function against the calls the evaluator counts is
`crates/driver/tests/proofs/cost_audit.rs`.

## `Partial`

A function that might not finish says `Partial` in its row, and so does
everything that runs it (docs/proposals/partial.md, stage 1). It's written
like an ability, but it has no operations and can't be handled; `Partial`
is reserved.

```
def collatzSteps: Nat -> {Partial} Nat
  | 1 => 0
  | n => 1 + collatzSteps (next n)     -- no termination check

-- run by `stitchwort run`
def main(): {IO, Partial} () := IO.print "${collatzSteps 27}"

-- A helper that's given a recursive function must be polymorphic in the
-- rest of its row (`| e`): the recursive calls are requests that only the
-- recursive definition can answer.
def useP (k: Nat -> {Partial | e} Nat) (n: Nat): {Partial | e} Nat := k n

def loop: Nat -> {Partial} Nat
  | 0 => 0
  | n => useP loop (n - 1)
```

- Calling a partial function in code whose type doesn't say `Partial` is
  `E-PARTIAL`. Mentioning one is fine: `u => collatzSteps 3` is a total
  value, and partial functions can be passed around and stored.
- A total function fits where a partial one is expected; not the other way
  round. A row variable used only in rows, `{e}` or `{A | e}`, may stand for
  a partial row, so `List.map xs f` takes a partial `f` and is then partial
  itself, and so are `List.filter` and a handler round a partial program
  (`Fail.toResult`, or one of your own). So is a local helper that calls
  something in `e`, whether its type is written or not; one that runs nothing
  that may be partial is total, also in a definition that says `Partial`. If
  the row the compiler works out for a helper isn't the one you need, write
  its type: `let h: Nat -> {Partial | e} Nat := k => …`.
  Where the body needs `e` total (it puts a callback in a data type's field,
  say), `e` stands for total rows only. A callback whose type has no row must
  finish.
- Definitions that call each other must be all partial or all total
  (`E-PARTIAL-MIXED`). A partial one is partial once it has the parameters
  its arms or parameters name: `def mk (n: Nat): Nat -> {Partial} Nat :=
  …` is total, returning a partial function.
- Inside its definition, a partial recursive function as a value can't be
  passed to a helper with a fixed row (`E-PARTIAL-CALLBACK`) or returned
  (`E-PARTIAL-ESCAPE`); its type parameters come first and every recursive
  call passes them on unchanged (`E-PARTIAL-NONUNIFORM`).
- Only `stitchwort run` (on either runtime, or with `--js`), an executable from `stitchwort build`, `stitchwort test` and the playground run
  partial code. A test may call partial code, with nothing extra to write: it's a runtime check, and `stitchwort test` runs it as `stitchwort run` runs a partial `main`, with no tick limit, so a test that never finishes is a bug for whoever ran it to stop (D1183);
  the checker never does.

## Expressions

Loosest-binding first:

| Syntax | Meaning |
|---|---|
| `x y => e` | Function |
| `(x y: A) -> B` | Dependent function type |
| `[x y: A] -> B` | Function type with implicit parameters, filled in by the compiler |
| `[auto x: P] -> B` | An implicit proof of `P`, found from hypotheses in scope or a decision procedure (an `instance` returning `Decidable …`; an equation is decided by its type's `DecEq`); or, for an interface `P` (`[auto ord: Ord a]`), an instance ([Interfaces](#interfaces)) |
| `[auto P] -> B` | The same without a name, for an interface (`[auto Pretty a]`): it can't be referred to or passed by name |
| `auto` | A proof found as an `[auto h: P]` parameter's would be: a fact in scope, a check that can be run, or one of the short steps from the facts that [`auto`](#auto-the-term) lists. For a lemma's explicit premise (`Set.sizePopMin candidates candidate others auto`) or a record's proof field (`isHead = auto`); `(auto: xs.head = Some first)` says which fact (`import Std (auto)`; [`auto`](#auto-the-term)) |
| `byDecision` | A proof of a closed proposition with a decision procedure, by running it: an `[auto h: P]` argument under a name (`theorem t: Enter ∈ keys := byDecision`; `import Std (byDecision)`; [`byDecision`](#bydecision)) |
| `if c then a else b` | Both branches are needed, except on a line of a block with lines after it ([`if` lines](#if-lines-a-step-or-a-check-that-leaves-the-block)). On a `Bool`, or on a proposition with a decision procedure, as `if _: c then a else b` (Lean's way): `if x < y`, `if n <= hi`, `if d != 0` work on `Nat` and `Int`. It is the same term whether or not a branch uses the proof, `Decidable.elim` on the decision, which computes to a case on the decision's test (`Nat.leq x y` for `x <= y`), as the `Bool` `if` on that test does: a `match` on the test, or on the decision, refines it, and its branch equations (`f.eq.ifTrue`) have the `Bool` hypotheses `t = True` and `t = False` on the decision's test `t` when the branches don't use the proof. `c` is tried as a `Bool` first, exactly as before, so a `Bool` condition (`if xs == ys`) means what it always has; only if that fails is `c` tried as a proposition, with everything the first try did undone. A proposition nothing decides is `E-AUTO-NONE` at the condition (`E-INSTANCE-NONE` for an equation in a type without `DecEq`, as `if f = g` on functions); a condition that's neither is the `Bool` error. So do `&&`, `\|\|` and `not` on comparisons: `if x < y && y < z`, `if not (x < y)`. A condition that performs operations must be a `Bool` |
| `if h: P then a else b` | Decides `P` (at runtime if need be). `h: P` in `a`, `h: ¬P` in `b`. The branches may be proofs, in a theorem: `if h: m < n then Inl h else Inr arithmetic` (SW-1015) |
| `A -> B` | Function type |
| `A -> {E, F \| e} B` | Function type whose calls may perform abilities `E` and `F`, plus whatever `e` stands for |
| `handle e with \| return x => … \| op p, k => …` | Runs `e`, handling one ability; `p` is a name or a pattern that matches every value |
| `match e with \| p => a \| q => b` | Takes apart `e` by patterns; `match h: e with` also names an equation ([`match`](#match)) |
| `()` | The unit value, and its type |
| `(A, B)`, `(a, b)`, `(p, q)` | Tuples: `Pair A B`, `MkPair a b` and the pattern `MkPair p q`, by identity (a user's own `Pair` doesn't change it). Three or more nest to the right: `(a, b, c)` is `(a, (b, c))`. Where a type is expected (a function's domain, a definition of type `Type`) it's the type; otherwise it's the type if its first component's type is a universe. `(e)` is grouping, there is no one-element tuple, and an annotation inside needs brackets: `(a, (b: T))` or `((a, b): T)`. Components are in `Type` (not `Prop`), as `Pair`'s are. Where a proof of `∧` or `∃` is expected, or a tuple pattern matches one, the same brackets are `Both a b` and `Witness a b` (D3631): see [Proof tuples](#proof-tuples-building-and-opening--and-) |
| `x \|> f a b` | Pipe forward: `f x a b`, the value becoming the first argument. Tighter than comparisons, `&&` and `\|\|`, looser than `++` and arithmetic; left-associative. See [Pipe forward](#pipe-forward-) |
| `a \|\| b` | Or. On `Bool`s it's `if a then True else b`: `b` is evaluated, and its operations performed, only if `a` is `False`. Where a proposition is expected (a type, or `if h: …`) it's `Or a b` (constructors `Inl`, `Inr`), decided by `Decidable.orElse`, which decides `b` only if `a` is false. Looser than `&&`; groups to the right. See below |
| `a && b` | And. On `Bool`s it's `if a then b else False`: `b` is evaluated only if `a` is `True`. Where a proposition is expected it's `And a b` (constructor `Both`), decided by `Decidable.andThen`, which decides `b` only if `a` holds. Looser than `=`, `==` and `<`; groups to the right. See below |
| `a = b`, `a != b` | Equality and inequality (propositions). Not associative |
| `a == b` | Whether `a = b`, as a `Bool`, from the type's `DecEq` instance ([Interfaces](#interfaces)), as `if h:` and `!=` do. The library has instances for `Nat`, `Int`, `Bool`, `Char`, `Text`, `Ordering`, and for lists, tuples, `Option` and `Vec` of types with one (`[(1, "a")] == [(1, "a")]`). A declared data type or record gets one derived when it's declared, if its fields can all be compared: data with `DecEq`, the type itself, a type defined together with it (a syntax tree's `Expr`, `Item` and `Body`), those inside any earlier data type without indices (a nested type, `Packets (items: List Packet)`, also `List (List T)`, `Option (T, Nat)` and a program's own `Spaced Statement`), or proofs of any proposition (`type Dir = | L | R`, recursive types, `Tree Nat` for `type Tree (a: Type): Type = …`, value parameters). A module's own `instance T.instDecEq: DecEq T` replaces the derived one. `List (Nat -> Nat)` is `E-INSTANCE-NONE`, naming the element type that has none; so is a type with a function field, another proof field or a type field (or defined together with one), or nested in an indexed container (`Vec T n`), with a note saying why (naming the field or the container) |
| `a < b`, `a <= b` | Comparisons on `Nat` and `Int` (propositions, decided by computation), and through `Ord` on every other type with one. Not associative, but `<` and `<=` chain together: see [Chained comparisons](#chained-comparisons) |
| `a > b`, `a >= b` | `b < a` and `b <= a`: the same terms, so goals, messages and the printer show `<` and `<=`. No interface, no laws of their own. Same level as `<`; `>` and `>=` chain together, see [Chained comparisons](#chained-comparisons). Since `a > b` is `b < a`, `b` is the left operand and is evaluated first (the language is pure, so only the order of effects in an operand could show it). Usable wherever `<` is: `if x > 0`, conditions, tests, theorem statements (`theorem t (h: b < a): a > b := h`) and `calc` chains. `>>` is forward composition, below |
| `a ..< b`, `a ..= b` | A range of `Nat`s: `List.range a b`, the numbers from `a` up to, not including, `b`; and `List.range a (b + 1)`, through `b`. A list, so every list function works on it. Binds more loosely than `++`, tighter than the comparisons and `\|>`; not associative. See [Ranges](#ranges) |
| `a ++ b` | Joins two texts (`Text.append`) or two lists (`List.append`). Binds more loosely than `+`, and groups to the right |
| `a + b`, `a - b` | Addition (`Add.add`), and subtraction (`Sub.sub`; stopping at zero on `Nat`), on any type with the instance. Left-associative |
| `a * b`, `a / b`, `a % b` | Bind tighter than `+`. `/` and `%` are total, as in Lean: `a / 0 = 0` and `a % 0 = a`, on `Nat` and every `Int` division. Lemmas that need `b ≠ 0` (`Nat.modLt`) ask for it. `/` is the operand type's division: it rounds down on `Nat`, is Euclidean on `Int`, and is exact on `Rat` (`Rat.div`, also total; `Rat` has no `%`) ([`Rat` literals](#rat-literals)) |
| `g ∘ f`, `g << f`, `f >> g` | Composition: `g` after `f`, `Function.compose g f`, so `(g ∘ f) x` is `g (f x)`. `<<` is `∘`'s ASCII spelling, and `f >> g` is the same term as `g ∘ f`, written in the order the functions run. Tighter than `*` `/` `%`, looser than prefix `-` and `!` and application: `g ∘ f x` is `g ∘ (f x)`. `∘` groups to the right, `>>` to the left, to the same term; the two can't be mixed without brackets. See [Composition](#composition--and-) |
| `-e` | Prefix minus: `Neg.neg`, on any type with the instance; among numbers it makes its arithmetic `Int` ([Numbers](#numbers)). Binds tighter than `*` `/` `%` and looser than application and dots: `-x.abs` is `-(x.abs)`, `-18 % 100` is `(-18) % 100`. As an argument it needs a space before the `-` and none after it, after an operand: `f -5` is `f (-5)`, `f -x` is `f (-x)`, `f -x.abs` is `f (-(x.abs))`, `f -g x` is `f (-g) x`, and `f -2 * 3` is `(f (-2)) * 3` (a negative argument takes one atom, with its dots and `()` calls, as any argument does). Anything else is as above: `n-1`, `n - 1` and `n- 1` subtract, so `n -1` with `n: Nat` is an error (`E-NOT-A-FUNCTION`, with a note: write `n - 1`). A line break counts as a space, so an indented line `-x` continues the line above as a negative argument, while a block line `-y` at the block's column is a new statement. A `-` glued to a number, with no name, number or closing bracket touching it on the left, is part of the number: `-1.abs` is `(-1).abs`, `f -1.abs` is `f ((-1).abs)`, `-3.sub 5` is `(-3).sub 5`, but `x-1.abs` is `x - (1.abs)`, `- 1.abs` is `-(1.abs)` and `-x.abs` is `-(x.abs)`. So a method on a negative decimal applies to the negative number: `-2.5.den` is `2` (a `Rat`'s, [Numbers](#numbers)), and `Float.floor -2.5` is `-3.0`. May repeat, and `a - -b` needs the space (`--` starts a comment) (docs/proposals/negative-arguments.md, `examples/accept/negative-arguments.sw`) |
| `!a` | `not a`: prefix "not", written as `-` is. Binds tighter than `*` `/` `%`, `<`, `&&` and the rest, and looser than application and dots: `!xs.isEmpty` is `!(xs.isEmpty)`, `!f x` is `!(f x)`, `!a && b` is `(!a) && b`, `!x > y` is `y < (!x)`. May repeat (`!!a`). An argument `!` follows the rule for an argument `-` (a space or a continuation line break before it, none after it, an atom next, and not at the start of a block line): `f !x` is `f (!x)`, `f !x.done` is `f (!(x.done))`, and `f !g x` is `(f (!g)) x`. `x !in xs` is the separate operator `!in`. Like `not`, it's `Bool.not` on a `Bool` and `Not` where a proposition is expected, and `a != b` is unaffected |
| `f a b` | Application |
| `not a` | `Bool.not a`; where a proposition is expected, `Not a`. Only when `not` is the library's (a local `not` is an ordinary function) and has one argument: `List.map bs not` is `Bool.not` as a function. See below |
| `f (x := e)`, `f [x := e]` | Supplying the explicit or implicit parameter `x` by name. See [Named arguments](#named-arguments) |
| `_` | A hole the compiler fills in |
| `?` | A goal: a part not written yet. The checker says what must go there. See [Goals](#goals-) |
| `x`, `Nat`, `Succ` | Names. Constructors and data types start with an uppercase letter |
| `0`, `42`, `-5` | Numeric literals: a `Nat`, or an `Int` where one is expected (`Nat` by default; also a `Fin n`, `SafeNat` or `SafeInt` where one is expected); `-5` is an `Int` (or a `SafeInt`). See [Numbers](#numbers) |
| `'a'`, `'\n'`, `'\u{1F600}'` | `Char` literals: one Unicode scalar value. Escapes are `\n`, `\t`, `\r`, `\\`, `\"`, `\'`, `\$` and `\u{…}` with 1–6 hex digits; `\u{…}` must name a scalar value, so `'\u{D800}'` is an error. Text literals take the same escapes |
| `"héllo"` | `Text` literal: a sequence of Unicode scalar values (see [text-and-io.md](proposals/text-and-io.md)) |
| `"""` … `"""` | `Text` literal over several lines. See "Text blocks" below |
| `include "inputs/day04.txt"` | The `Text` in a file, read when the program is checked. See [`include`](#include) |
| `Type`, `Type 1`, `Prop` | Universes, `Type n` for `n` up to 65534. `Type 65535`, the largest universe, is the type of `Type 65534`; it parses, but has no type itself, so writing it is `E-UNIVERSE`, and a larger level is `E-PARSE` (docs/core.md, "Universes") |
| `(e: T)` | Type annotation |
| `[a, b, c]` | `List` literal. In an expression, `[x := e]` supplies an implicit argument and every other `[…]` is a list |
| `{ name = e, age }`, `{ p \| age = e }` | Record literal (with an expected type) and update ([Records](#records)). After a `:` or an arrow, `{` followed (after its `}`) by a type starts an ability row instead |
| `e.name` | A field, or dot notation: `T.name e …` for `e: T`, with `e` as the first argument. No spaces around the `.`; binds tighter than application; `f().x` is `(f()).x` (`name()` with no space is a call) |
| `.name`, `.drop 1` | Method section: `x => x.name`, `x => x.drop 1` (`Text.drop x 1`). A space before the `.` (or a bracket or line start). At the start of an expression it takes the rest: `(.id == id)` is `x => x.id == id`. See [Method sections](#method-sections) |
| `(== 'S')`, `(k +)`, `(&&)` | Operator section: `x => x == 'S'`, `x => k + x`; a bare operator is `a b => a && b`. Not `-`: `(- 1)` is the number. See [Operator sections](#operator-sections) |
| `byComputing` | Proof of `a = a` |
| `J (y p => P) base proof` | Transport along an equality |

**Interpolation.** Inside a text literal, `${e}` inserts `e` converted by its type's `Show` instance ([Interfaces](#interfaces)): `"Part 1: ${solvePart1 turns}"` is `"Part 1: " ++ Show.toText (solvePart1 turns)`, and `"n = ${2 + 3}"` is `"n = 5"`. Text and characters are inserted as they are (`"${"tea"}"` is `tea`), and quoted inside lists, tuples, records and constructors (`"${["a", "b"]}"` is `["a", "b"]`). The expression may contain braces and nested text literals, as in `"${f "x"}"`. A `$` not followed by `{` is an ordinary character; write `\$` for a literal dollar sign: `"cost: \$5"`. In a `"…"` string the `${…}` must close on its line (a `"""` text's too): a line break inside it is `E-PARSE` pointing at the `${`, and the fix is to bind the value first, `let total := x + y`, then `"total: ${total}"` (`examples/reject/string-interpolation-lines.sw`).

**Text blocks.** A text literal over several lines is written between `"""` and `"""`, as Java's text blocks, Swift's and Scala's multi-line strings are, for a puzzle's example input in a test:

```
def example: Text := """
  L68
  L30
    R48
  """
-- is "L68\nL30\n  R48\n"
```

- **The text starts on the line after the opening `"""`**, which holds nothing else (spaces aside); `"""x"""` is `E-PARSE`. One rule, as in Java, and a one-line text is `"x"`, so nothing is lost. The newline after the opening `"""` isn't part of the text.
- **The common indentation is removed**: the fewest leading spaces among the lines with something on them and the closing line, when `"""` is alone on it (Java's rule). So the literal can be indented with the code around it, and a closing `"""` indented less than the text keeps the difference: `"""⏎····a⏎··"""` is `"··a\n"`. Lines of only spaces don't count and become empty; spaces at the end of other lines stay. A tab in the indentation is `E-PARSE` (as in code); tabs elsewhere in a line are ordinary characters.
- **The closing `"""` decides the ending.** Alone on its own line, the text ends with a newline after its last line (`Text.lines` ignores it, so `example.lines` is the ten lines above and nothing more). Right after the last character, there is none: `"""⏎  a⏎  b"""` is `"a\nb"`. `"""⏎"""` is `""`.
- **Escapes and `${…}` are as in `"…"`**, read after the indentation is removed: `\n`, `\t`, `\u{…}`, `\$`, `\"`. A `"` or `""` needs no escape; three in a row do (`\"""`; `\"\"\"` also works). A `${…}` stays on one line (`E-PARSE` otherwise), so it can't hold a `"""` text. It ends at the `}` the lexer closes it with, so a `}` in a literal inside it (`${f "}"}`, `${g '}'}`) doesn't end it. A `--` comment inside one runs to the end of the line, so it takes the closing `}` with it; the error names the comment.
- **Line endings are read as `\n`**: a CR before an LF is dropped.
- **It is an ordinary text literal**: the same term as the `"…\n…"` it stands for, with the same hash (`crates/driver/tests/projects/compact_text.rs`), and still compact. Examples: `examples/accept/text-block.sw`.

A partially applied constructor is a function: `Succ` on its own means `n => Succ n`.

### Named arguments

`(x := e)` passes `e` for the explicit parameter named `x`, and `[x := e]` for the implicit or `auto` parameter named `x`: the brackets are the declaration's. They go in any order, mixed with positional arguments, and the call is exactly the positional one, with the same term and hash (`crates/driver/tests/elaboration/named_arguments.rs` names the arguments of every call in `examples/accept` and compares the hashes).

```
def clampTo (low: Nat) (high: Nat) (value: Nat): Nat := …

clampTo (value := 50) (high := 10) (low := 0)      -- clampTo 0 10 50
clampTo 0 (value := 50) (high := 10)               -- the same
place (y := 2) 1                                   -- place 1 2: 1 takes the first free parameter
[1, 50, 200].map (clampTo (low := 5) (high := 100)) -- value => clampTo 5 100 value
pick [label := "a"] [count := 3] 1                 -- implicits in any order
```

- **Filling.** Arguments fill parameters in the order they're written: a named one takes its parameter, a positional one the first explicit parameter still free, and implicits are inserted as for a positional call. A call means the same however it's bracketed: `(place (y := 2)) 1` is `place 1 2`, and in `(place 1) (x := 2)` the `x` is already given. A name given twice, or given after a positional argument has filled it, is `E-DUPLICATE-ARGUMENT`; a name the function doesn't have is `E-UNKNOWN-NAME`, listing its parameters (`(low)`, `[step]`); the wrong bracket is `E-NAMED-BRACKET` ("`count` is an implicit parameter: write `[count := …]`").
- **Leaving parameters out.** Explicit parameters before the last one given that the call leaves out make it a function of them, in their order, with their names: `clampTo (high := 10)` is `low value => clampTo low 10 value`, of type `(low: Nat) -> (value: Nat) -> Nat`, so `(clampTo (high := 10)) (value := 4) (low := 5)` works. Parameters after the last one given stay as in a partial application. A parameter left out is a variable of that function, never inferred from the other arguments: `use (xs := three)` with `use (n: Nat) (xs: Vec Nat n)` must work for every `n`, so it's `E-TYPE-MISMATCH`, with a note to write `(n := 3)`. Where a value is expected, such a call gets a note naming what it's still waiting for.
- **Where the names come from.** The function's declared type: a definition's or constructor's signature, a parameter's or `let`'s annotation (`let g: (start: Nat) -> (stop: Nat) -> Nat := between` renames them), an annotated expression, or a `let` without annotation that keeps its value's type. A partial application keeps the rest of the names. A type synonym, or a result type a definition computes from the parameters (`def scaler (n: Nat): Scaler n`), gives the names of what it computes to once the arguments before it are given: `scaler 2 (plus := 1) (by := 5)` is `(scaler 2) (plus := 1) (by := 5)`. Never unification: in `(if c then f else g) (low := 1)` the names aren't known (`E-UNKNOWN-NAME`, with a note to annotate). A name a function type repeats is `E-AMBIGUOUS` (pass those by position).
- **Everywhere a call is.** Dot notation (`corner.scale (plus := 1) (by := 2)`, the receiver filling the first explicit parameter), method sections (`.shift (dy := 1) (dx := 2)`), pipes (the value on the left fills the first explicit parameter still free: `5 |> clampTo (high := 3) (low := 0)`), constructors (`Circle (id := "a") (radius := 1)`) and proofs (`between (high := h) (low := l) = between l h := byComputing`). A data type's parameters, and the forms of quotients, are given by position where the type is written (`List Nat`).
- **A type's parameters on its constructors** (D3514). A constructor takes its data type's parameters as implicit arguments, named as in the type's header, so they're given in square brackets whatever their bracket there: `Nil [a := Nat]`, `Cons [a := Nat] 1 Nil`, `None [a := Text]`, `MkPair [b := Bool] [a := Nat] 1 True` with `type Pair (a: Type) (b: Type)`. They mix with the constructor's fields, named or positional, and its own implicit fields (`VCons [a := Nat] [n := 0] 1 VNil`), and an `auto` parameter is named as one (`[ord := …]`). This says the type where nothing else does (`(Nil [a := Int]).length`); where the expected type says it too, they must agree, or it's `E-TYPE-MISMATCH` between the whole types ("expected `List Nat`, but this has type `List Text`"). The errors are a function's: a name that is neither a field nor a parameter is `E-UNKNOWN-NAME`, listing both ("its parameters are `[a]`, `(head)` and `(tail)`"), a name given twice `E-DUPLICATE-ARGUMENT`, and round brackets `E-NAMED-BRACKET`. By position they're not arguments: `Nil Nat` is `E-NOT-A-FUNCTION`, with a note to write `Nil [a := …]`. An implicit field of the same name as a parameter hides it, as in the declaration, so `[n := …]` still names the field. Patterns don't take them, since the type of what is matched fixes them: `| Cons [a := Nat] x _` is `E-UNKNOWN-NAME`, with a note saying so (`examples/accept/constructor-type-parameters-named.sw`, `examples/reject/constructor-type-parameter-*.sw`).
- **Run order.** In a computation, every argument runs once, where it's written, then the call, as for a positional call (`f (b := say 2) (a := say 1)` prints 2 then 1). A stage of the function (an effectful function returning a function) runs when the parameters before it are given: at the call if they're all given, and otherwise inside the function the call makes, each time it's called (with `staged: (x: Nat) -> {Log} ((y: Nat) -> (z: Nat) -> Nat)`, `staged (z := 3)` is a `(x: Nat) -> {Log} ((y: Nat) -> Nat)` that runs `staged x` when given `x`). An argument whose type needs a parameter that a later computation gives, or that the call leaves out (`use (xs := readVec()) (n := readNat())`), is `E-EFFECT-ORDER`: bind it with `let` first. A positional call gets the same error when an earlier computation's type needs a later one's result (`sized (readVec()) (say 2) byComputing`, with `sized [n: Nat] (xs: Vec Nat n) (k: Nat) (same: n = k)`).

- **In the editor.** `stitchwort fmt` keeps `(x := e)` and `[x := e]` as written, with one space around `:=`. The language server offers the parameters not yet given by name when you type `(` or `[` after a function (`clampTo (` offers `low`, `high` and `value`), and hovering a name in `(x := e)` shows the parameter's type. Going to the definition from the name is not supported yet.

Examples: `examples/accept/named-arguments.sw`, `examples/accept/named-arguments-effects.sw`, `examples/reject/named-argument-*.sw`. Design: [named-arguments.md](proposals/named-arguments.md).

### Goals, `?`

`?` stands for a part of a proof or program you haven't written yet. The checker carries on past it and reports, at each `?`, the **goal**: what has to go there, after `⊢`, and the names in scope with their types (a `let`'s with its value too). A `?` can go anywhere an expression can.

```
theorem timesOne ∀ (n: Nat): n * 1 = n :=
  match n with
    | Zero => byComputing
    | Succ k => ?
```

```
[GOAL] Goal: in `timesOne`
   ╭─[ add.sw:4:17 ]
   │
 4 │     | Succ k => ?
   │                 ┬
   │                 ╰── k: Nat
   │                     ⊢ k * 1 + 1 = Succ k
───╯
1 goal open
```

- **Inside a branch, the goal is the branch's.** Above, `n` is `Succ k`. Goals are shown as written, with the branch's values put in, and when what the goal computes to prints differently, a second line `computes to …` follows (dimmed in the editor and the playground, plain in the terminal; D3522). In a `True` branch, `(if True = True then n else limit) ≤ limit` is followed by `computes to n ≤ limit`; a goal that computes to the same text has one line. The `computes to` line is cut at 240 characters; hypotheses are shown as the checker has them, with no second line. There is no switch between the forms. A sum stuck on an unknown is shown with its number last, as sums are written (`x + 3`, `x + 1`), though `+` computes it to `3 + x` or `Succ x`; a `Succ` written as one, in the source or a pattern, is shown as `Succ k` (the rule: [nat-add-recursion.md](proposals/nat-add-recursion.md) §10, "Printing sums"). A name the branch replaced isn't listed; one that can't be referred to there (shadowed) is shown as `n✝`. Where nothing says what type the `?` has, the goal says "the type here isn't known yet".
- **At an arm, the goal is the arm as written.** A branch is split only as far as the arm's own patterns go: in a catch-all (`_`, or `other`) after `"ab"`, the goal is `p s` (or `p other`), not the characters the other arms' tests took `s` apart into, and a catch-all after `Some True` is the goal for `o`, which includes `None`. A `match` on an expression shows the expression (`p (q s)`). Such an arm is checked once for each way the arms above it can fail to match, so the goal says "this arm is checked in 4 cases", and an error in its body names the case ("where `s` is `"ab" ++ …`"). An indexed family's split is undone the same way (the index with it), a hole under a lambda shows the arm's goal after the lambda's arguments, and an or-pattern's alternatives each count as a case. Where the hole's goal isn't the arm's (an argument of a call, a goal the body has already changed), the goal and the context are the last case's, and the note says so. Only the display changes: the body is still checked in every case, so `f s` still computes to `f`'s own catch-all in the arm. `computes to …` appears only where something stepped in the last case (not where the goal is just the shown one with the case's value put in), and is what it computes to, with a text's cells written as `s` where it occurs whole; a closed value like `Blue` is left as computed, so `f c = Blue` computes to `Blue = Blue`, and the unprovable `False = True` of a skipped `Some False` stays visible. A `match e: s` equation keeps the case's shape, since `rewrite` can use it (`examples/goals/arm-as-written-*.sw`, docs/proposals/catch-all-goals.md).
- **A computation is shown as the program written** (SW-7784). A goal or hypothesis about code that uses abilities, such as `answered: Throw.toResult (() => Now.fixed now (() => check ask)) = Ok booked`, never shows what the compiler made of it. A thunk is `_ => …`, whichever pattern it was written with (`() => …` here): the term records only that the argument is ignored. A call of a function whose row is narrower than the caller's is the call (`check ask`), without the conversion between rows. A computation that has reached an operation is `let r := Now.minute (); rest`, the operation and what runs with its reply, or the operation alone where nothing follows; a call written inside another, `(find key).map f`, is shown there and not as a `let` of its own; a returned value is the value. A row on its own is `{Now, Throw ApiError}`. A handler that has started on a computation it can't finish (after a `match` computed the hypothesis, say) is `(handle c with …)`, where `c` is what the computation does next; its clauses aren't shown, a note under the goal says so, and like `(match s with …)` that text is the one form here that doesn't read back. Only a message that has to show hidden arguments, because two terms differ in nothing else, shows the compiler's calls as they are.
- **A declaration with a `?` is unfinished, not wrong.** Each `?` becomes an *assumption* of its goal, and the declaration, and everything that uses it, is checked by the kernel assuming the goal holds (docs/proposals/using-unfinished-proofs.md): so you can state a lemma, leave its proof as `?`, and use it in the main theorem first (Lean's `sorry`), and a mistake in the main theorem is reported now. Nothing that relies on a goal is finished, or trusted, and nothing says it is: `check`, `stitchwort goal` and `audit` each say what relies on which goal (below). A use that has to compute through a `?` (`byComputing` on `half 1` while `half`'s `Succ` branch is `?`) *can't be checked until the goal is filled*: it isn't checked at all, rather than being an error, and the tools say so per declaration. These are two different states, and the output keeps them apart: a declaration that *relies on* a goal was checked, assuming the goal holds; one that *waits for* a goal was not checked. A definition with a `?` also has equation lemmas (`half.eq1`, `half.eq2`); they rest on the goal too, so they're unfinished as well. A `?` whose goal can't be stated on its own (it mentions the declaration it's in, or a `match` lifted from it, or what's still unknown) isn't assumed: its declaration, and what uses it, aren't checked at all until it's filled.
- **`check` says what relies on the goals.** After the goals it prints the count, then a line for what relies on them and one for what can't be checked yet, naming each of those and the goal it waits for (D3505):

  ```
  2 goals open, reported as warnings (`--strict` or `check: open-goals: error` makes them errors); `stitchwort audit` fails what relies on them
  3 declarations rely on open goals, checked assuming they hold (`stitchwort goal` lists them)
  1 declaration can't be checked until a goal is filled (not checked at all):
    Demo.halfOne  needs `half`'s goal (src/Demo/Demo.sw:11:17)
  ```

  Under `--strict` (or `open-goals: error`) the first line is just `2 goals open` and `check` exits 1. A line is left out when it has nothing to say. Counts are of declarations written in source; the lemmas the compiler makes for one are folded into it. The list of what can't be checked shows the first 20.
- **`check` says which declarations have errors** (SW-2943). Before the goal lines it prints the count of declarations with an error and the first three, then those that can't be checked until an error is fixed, each with the declaration with the error it needs and where that is reported:

  ```
  3 errors: in `A.broken`, `A.doubleTwo` and `A.test "own error"`
  4 declarations can't be checked until an error is fixed:
    A.twice              needs `broken` (src/a.sw:5:29)
    B.quadBroken         needs `broken` (src/a.sw:5:29)
  ```

  Each declaration counts once however many diagnostics it has, and a line is left out when it has nothing to say. Any error makes `check`, `test` and `audit` exit 1, under every setting, except that a `check` which stopped before finishing exits 3 (next): there is no `errors: warn`, since an open goal is a gap the author declared and an error is not (D-d of docs/proposals/tests-with-errors.md). The list shows the first 20.
- **A `check` that doesn't finish exits 3** (SW-4032). Running out of a resource (evaluation steps, time, recursion depth, or a value too large to write out) prints one extra line to standard error after the diagnostic, saying that it stopped early and why, and naming the declaration it was checking when that is known: ``check stopped early: ran out of resources: …, while checking `big` ``. A signal that ends it from outside (`timeout`, Ctrl-C, `SIGHUP` or `SIGQUIT`) prints ``check stopped early: stopped by SIGTERM`` (or the signal's name) and exits 3 too. An internal budget that gave up (`cases`, `rewrite repeatedly`, an instance search) is an error in a check that did finish: it exits 1, as any other error does, and prints no early-stop line. A check that finishes is unchanged: 0 if nothing failed, 1 if it finished and found an error or an open goal.
- **A crash inside Stitchwort is an `E-INTERNAL` error** (SW-4918, SW-4979): a panic in `check`'s worker, or in any other command except the language server and the REPL, is reported as `E-INTERNAL` naming the namespace being checked (when there is one) and the panic's message, and the command exits 1, as for any error. It is a bug in Stitchwort to report; a mistake in std's own source (a duplicate name, two files importing each other) is an ordinary error naming the file instead.
- **Any command that runs out of stack exits 4** (SW-5126): a pass with no depth guard recursed too deep, an internal error, and standard error says `error: Stitchwort ran out of stack (an internal error: a pass with no depth guard); please report it`.
- **Open goals warn by default** (D3817, Matt, 30 Nov 2026, replacing D3494's default of failing): `check`, `test` and `run` carry on past a `?` and report it as a warning, with the same message and place, so a project with holes passes while it is being written. The line after the goals says how to make them strict, and `check` exits 0 if nothing else fails. `test` runs the tests of what's finished, and a test that reaches a `?` standing for data fails (below). `eval` and the REPL refuse an expression that uses something unfinished, except one that relies only on `?`s standing for data. `axioms` lists the open goals a declaration relies on, beside its axioms: `open goal in `Demo.addComm` (src/Demo/Demo.sw:3:46): ∀ (n m: Nat) => n + m = m + n`. For a declaration that waits for a goal, it names the goal instead.
- **Strict on demand** (D3817): `--strict` on `check`, `test`, `run` and `build` (a file or a project) makes an open goal an error, so the command fails as it did before the default changed: `check` prints each as a goal and "N goals open" and exits 1, `run` and `build` write "nothing was run" or "nothing was built" and stop. A project can ask for it always with `check: open-goals: error` in its `stitchwort.yaml` (`fail` is the same; `warn` is the default; any other value is `E-PROJECT-CONFIG`), and `--strict` overrides `warn`. `--strict` is only about open goals: other warnings stay warnings. The repo's own checks are strict: `aoc/`, `games/rogue/`, `tools/fmt/` and `apps/whereabouts/` set `open-goals: error`, and `check --std` always fails on an open goal in the library; `sf/` and `book/`, whose exercises are holes, stay on `warn`.
- **Tests, `run` and `build` with holes** (D3489, D3500, D3777, D3818): `stitchwort test` runs every test, and one whose code reaches a `?` standing for data (directly or through what it calls) stops there and fails, saying where: ``reached `?` at src/Demo/Demo.sw:11:17 (`half` isn't written yet)``, so the run exits 1 until the function is written; one that takes only branches that are written passes or fails on its merits. A test that only mentions a theorem with an open goal still runs, and its line says what it assumes, the first three names and then `and N more`: ``✓ … ran  (assuming `exercise`)`` (proofs are erased when a test runs). `run` and `build` (native, `--machine` and `--js`) also go ahead with a program that relies on open goals, after a warning that lists them and says which stand for data (the run stops if it reaches one) and which for proofs or types (erased, but a cast along one stops the run if it's reached): ``warning: this program contains 2 holes: `half`'s (a.sw:3:10), `same`'s (a.sw:9:36); 1 stands for data (the run stops if it reaches one), 1 for proofs or types (erased, but a cast along one stops the run if it's reached)``. A run that reaches a `?` standing for data stops with the same message as a test, ``[E-UNREACHABLE] Error: reached `?` at a.sw:3:10 (`half` isn't written yet)``, pointing at the `?`, and exits non-zero: 1 under `run`, 2 from a built executable. `audit` still fails each unfinished theorem and everything that uses one, and so never counts what relies on an open goal as proved, under either setting. A program that relies on a declaration with an error isn't run. A cast along a proof that relies on a `?` (a `J`, a `rewrite` in code, or a `match` on a proof of a proposition with indices, such as an equality type of your own), whose statement may be false, stops the run there if it is reached, with the same message naming that `?`, on every runtime (D3820); a run that doesn't reach it runs as usual. In a program that relies on a hole (its entry point, or an export of a build, reaches one through what it uses; a `?` elsewhere in the files, which the program never uses, changes nothing), a cast whose proof can't be shown to rely on none stops too (a proof taken out of a field of data, there or inside a definition the proof goes through, as in `proofOf box`; one bound by a lambda; or a parameter of a function passed as a value), naming the first `?` the program relies on; a cast along a proof that relies on no `?` runs. `eval` and tests still refuse such a cast.
- **`stitchwort goal` with no `--at` lists every open goal** of the project and what depends on it (D3505):

  ```
  $ stitchwort goal
  2 goals open

  `Demo.addComm`  src/Demo/Demo.sw:3:46
    ⊢ n + m = m + n
    relied on by: Demo.rearrange

  `Demo.half`  src/Demo/Demo.sw:11:17
    ⊢ Nat
    relied on by: Demo.halfZero
    can't be checked until it is filled: Demo.halfOne
    its equation lemmas (`Demo.half.eq1`, `Demo.half.eq2`) are unfinished too
  ```

  A goal's declaration is named in full, with the place of its `?`. `relied on by` are the declarations checked assuming the goal holds, directly or through what they use; `can't be checked until it is filled` are those that wait for it. Long lists show the first eight. `--json` prints `version` (1), `open`, and `goals`, each with `declaration`, `file`, `line`, `column`, `goal` (what must be shown), `reliedOnBy`, `blocking` and `equationLemmas`, in full. Exit status 0; 1 if the project doesn't check. A goal whose statement couldn't be assumed (see above) is listed with nothing relying on it. `stitchwort goal NAMESPACE…` checks only those namespaces, each with every namespace under it, and what they use (as `check NAMESPACE…` does) and lists the open goals in them (`A` also takes `A.B` and `A.C`, not `AB`; SW-5310), so a proof lane sees the goals of what it touched without checking the whole project (SW-4136); it takes no `--at` or `--summary`.

  `stitchwort goal --summary` counts the goals per namespace instead, in the project's order, so a reader working through a book sees their progress chapter by chapter: one line each, `Book.Computing: 6 open` or `Book.Intro: done`, then `11 goals open in 2 of 3 namespaces`. With `--json` it prints `{"namespaces":[{"name":…,"open":N}],"open":N}`. Exit status 0; 1 if the project doesn't check.
- **`?` is never filled in by the compiler**, unlike `_`. Where `_` stands for a proof the compiler can't work out (`E-UNSOLVED`), the error suggests writing `?` there to see what's needed.
- Examples: `examples/goals/` (each one's goals are in `crates/cli/tests/snapshots/examples__goals__*.snap`). The design: [lsp-goal-holes.md](proposals/lsp-goal-holes.md).
- **The editor shows the goal anywhere, not only at a `?`.** The Goals panel ("Stitchwort: Show Goals") follows the cursor through the whole file: in a proof it shows the names in scope and `⊢` the goal of the expression there, in a program `expected T` (with `has type U` below it when the expression's own type differs, or `has type T` alone where nothing was expected). On a step of a proof (a `rewrite` rule, an arm's pattern, a `calc` line, a parameter, a `let`, a branch of `if h:`) it shows the goal before the step and after it, as `goal --at` does (below). It asks the server's `stitchwort/contextAt` once the cursor has rested about 0.3 s, and keeps the previous answer until the next arrives (docs/proposals/goal-at-any-point.md, stage 1). The playground has the same panel under the editor, asking the same two requests after the same pauses; it appears at the first answer, and where the server has nothing the last answer stays, dimmed, with a note (as in VS Code).

### Who uses a declaration, `stitchwort uses`

`stitchwort uses NAME…` lists the declarations of the project that refer to each NAME: a full name (`Fmt.HangProofs.staleBlocks`), or a short one that only one declaration of the project has (an ambiguous short name exits 2 and lists the candidates). It reads the checked terms (statement, body, validators) rather than the text, so two namespaces defining the same short name are told apart, and it is what a proof lane needs before changing or moving a lemma. Users are grouped by namespace, each with `FILE:LINE`; tests count as users, and a `match` lifted out of a declaration is credited to it. `--json` prints `version` (1) and `declarations`, each with `name` and `users` (`declaration`, `namespace`, `file`, `line`). `stitchwort uses --unused NAMESPACE…` lists instead the definitions and theorems in those namespaces (and under them) that nothing else in the project refers to, leaving out tests and `…Example` theorems; a declaration only a test or another unused declaration refers to counts as used; `--json` gives `unused`. With `--unused --dead`, it lists instead every declaration in those namespaces that no root reaches, where the roots are tests, `…Example` theorems, declarations outside those namespaces, and each name given with `--root NAME` (repeatable, resolved like NAME); a declaration only other dead declarations refer to is reported too, and `--json` gives `dead`. Types are not looked up or listed as users yet. Exit status 0; 2 for an unknown or ambiguous name; 1 if the project doesn't check.

### The goal at a point, `stitchwort goal --at`

`stitchwort goal --at FILE:LINE[:COL]` prints the goal and the names in scope at a point of a file, without a `?` there (stages 2 and 3 of [goal-at-any-point.md](proposals/goal-at-any-point.md)): the command-line form of the editor's Goals panel (above), for agents and scripts. It also answers in the standard library's files (`crates/elab/src/std/Nat/Arith.sw:20`, a core file too), checking the file from source with the cache off for the core (SW-3595).

```
$ stitchwort goal --at chain.sw:9
chain.sw:9:3
in `swap`
  a: Nat
  b: Nat
  ⊢ a + b = b + a
```

On a **step** of a proof, the place where its goal changes, it shows the goal before the step and after it, and marks with `+` the names the step brings into scope:

```
$ stitchwort goal --at basics.sw:4:26
basics.sw:4:26
in `multN0M0`, rule 2 of 2 of `rewrite`
  p: Nat
  q: Nat
  before ⊢ q * 0 = 0
  rule   q * 0 = 0
  after  ⊢ 0 = 0

$ stitchwort goal --at basics.sw:14:5
basics.sw:14:5
in `chain`, line 2 of 2 of `calc`, `_ = c`
  a: Nat
  b: Nat
  c: Nat
  h1: a = b
  h2: b = c
  so far a = b
  line   ⊢ b = c
```

- **The point**: line and column count from 1 (the column in characters); without a column, the line's first character that isn't a blank. The answer is for the step the point is on, else the smallest expression checked there, whose `range` the JSON gives. The first line after the point names the declaration, and the step if there is one.
- **Steps**: a rule of a `rewrite` (before, the rule's equation as used, after; for `rewrite … at h`, `h`'s type before and after); an arm's pattern up to its `=>` (the `match`'s goal, the pattern's variables, the arm's goal); `match … with` itself (its goal); a `calc` line up to its proof (`so far`, what the lines before it prove, and `line`, its statement); a lambda's parameter; a `let`'s name; the `then` and `else` of `if h:` (with `h: c` or `h: ¬c`); and a declaration's signature (`the statement`: its body's goal, with the parameters in scope). In a step's proof or body the answer is that expression's, as anywhere else.
- **Goals**: in a proof, `⊢` the goal: what the expression has to prove, also when it fails to (an unknown name, a proof of something else). In program code, `expected T`, and below it `has type U` when the expression's own type differs (`def widen (n: Nat): Int := n` on `n`); where nothing was expected, `has type T` alone. Goals print as `?` goals do: as written, then `computes to …` when that differs. Arithmetic computes as it is checked, so `theorem addZero (n: Nat): n + 0 = n := byComputing` shows `⊢ n = n` on `byComputing`, the statement as the checker holds it, with no second line. A step's `before`, `after` and `so far` lines each get the second line under them when they differ.
- **Scope**: as for `search --at`: a file on its own is read as `check FILE` sees it, and a file of a project (found from the file's folder up, or `--project DIR`; under its source folders) is read in the project through its check cache. The file is checked again with a probe at the point, so the command takes about as long as `check` of the file; the steps are recorded only for the declaration the point is in, and only on this request, never by `check`.
- **Exit status**: 0 with an answer; 2 with none there (a comment, a blank line, or a declaration whose checking stopped before the point) or for a bad argument (`E-GOAL-AT`: no line, unreadable file, a project that doesn't contain the file); 1 for a file that doesn't parse (its errors are printed).
- **`--json`**: `version` (2), `at` (`file`, `line`, `column`, as given or as the line's first character) and `declaration`, then `context`: `kind` (`proof` or `program`), `target` (the goal as written, or the expected type), `targetComputed` (what it computes to; null when it prints the same), `checked`, `hasType` (the type found, when it isn't `target`; else null), `range` (`line`, `column`, `endLine`, `endColumn` of the expression or step, 1-based, columns in UTF-16 units), `locals` (each `name`, `type` and, for a `let` of data, `value`) and `step`: null, or `form` (`rewriteRule`, `arm`, `match`, `calcLine`, `lambda`, `let`, `if`, `statement`), `description` (as the text heading says it), `range`, `index` and `of` (from 1: rule 2 of 2), `kind`, `before` and `after` (as written) with `beforeComputed` and `afterComputed` (null when the same), `adds` (the names it brings into scope), `rule` and `target` (`h` of `rewrite … at h`). On a step, `target` and `locals` are the goal after it and the names in scope there. With no answer, `context` is `null` (exit 2). An error is `{"ok": false, "version": 1, "error": {"code", "message"}}`.
- **Not yet**: every step of a declaration in one call (`--steps`) and the editor's Next/Previous Step commands; what `cases` split into and which facts `arithmetic` used; goals after an error in the same branch.

### Counterexamples to a theorem

When a theorem's statement checks but its proof doesn't, or its whole proof is `?`, the compiler tries the statement on inputs: every small one first, then random larger ones. If some input makes every hypothesis true and the conclusion false, the statement itself is false, and the error (or the goal) says so in a note, with that input and, for an equation, both sides there:

```
theorem subAdd ∀ (a: Nat) (b: Nat): (a - b) + b = a := byComputing
```

```
   │ Note 2: this statement is false; a counterexample:
   │           a = 0
   │           b = 1
   │         `a - b + b = a` is false at those values:
   │           left:  1
   │           right: 0
```

- **Only a found counterexample is shown.** Finding none says nothing, and is never a reason to think the statement is true: only a proof is. Nothing about the search can make a declaration check.
- **What's tried**: first every input up to a size, smallest first, so a counterexample found then is a smallest one: `Nat`s and `Int`s by size (0, 1, −1, 2, …), every data type and record of the program and the library by its constructors (`Bool`, `List`, `Option`, pairs, your own types), `Char`s from `'a'`, `'b'`, `'0'`, `' '`, `Text` over those (`""`, `"a"`, …), `Float`s from `0.0`, `1.0`, `-1.0`, `Fin n` and `Vec a n` for a known `n`, and maps and sets made with `Map.fromList` from lists of pairs. Then random inputs, growing to lists of 40 elements and numbers up to 40 (a list's elements share its size, so a long list's elements are small), with numbers at a machine word's edges (2^32, 2^63, 2^64 − 1, 2^64, …), the numbers over 40 that the statement and the program's definitions it reaches compare against, each with the one before and after it (a tariff whose bands end at 1,000 and 20,000 is tried at 999, 1,000, 1,001, 19,999, …; at most 16 such numbers, from at most 64 definitions, the library's left out; `examples/reject/counterexample-tariff-band.sw`), any character (non-ASCII ones too), and `-0.0`, NaN and the infinities. A random counterexample is shrunk: numbers toward 0, list elements removed, each part made smaller, while it's still a counterexample. Up to 2,000 inputs (half small, half random) and about 200 ms. Random inputs are seeded from the statement, so the same statement always gets the same answer. A type parameter, `[a: Type]`, is taken to be `Nat`, and the note says `(with a := Nat)`.
- **Proof fields**: a record like `{ lo: Nat, hi: Nat, ok: lo <= hi }` is made only where its proof field holds, decided by computing it at the fields made (an equation whose sides compute to the same value, or a conjunction of them): no counterexample has `lo > hi`. A proof field that doesn't compute to equations leaves the type out. Making the inputs has an allowance of its own, two million evaluation steps for a failing proof: a proof field that takes longer to compute (`ok: slow 30000000 = True`) ends it, and the error comes without a counterexample unless an input already made is one (`examples/reject/counterexample-slow-proof-field.sw`).
- **Hypotheses are filters**: an input that makes one false is skipped, and later hypotheses may use earlier ones' proofs. With the hypothesis `(h: b <= a)` added, `subAdd` is true, and its (still wrong) proof gets no note. A hypothesis that says what a call gave, `(shown: shownTo world user id = Ok parcel)` with `parcel` a parameter the call doesn't mention, is not only a filter: the search runs the call on the reference evaluator and takes `parcel` from its value, so only `world`, `user` and `id` are made, smallest first. The input is skipped if the value is another constructor. The equation may be the other way round, and give several parameters inside constructors, pairs and records; a second hypothesis about a parameter already given is a filter (`examples/reject/counterexample-taken-from-hypothesis.sw`). If the run doesn't finish or its value isn't data, as when it performs an operation none of its handlers takes, there is no answer for that input; where the hypothesis can be decided, the search then starts again with every parameter made. So a statement about what a service answered under its handlers is tried on what it did answer, whether or not parcels can be compared (`examples/reject/counterexample-service-shows-anothers-parcel.sw`); such a search runs on the reference evaluator throughout, within the same number of inputs and time.
- **What's left out, silently**: statements with a function parameter, a parameter whose type depends on another (`(n: Nat) (i: Fin n)`), a type with indices (other than `Fin` and `Vec` of a known size), a function field, or a proof field that doesn't compute to equations; and a hypothesis or conclusion nothing decides (`if` couldn't decide it either: `=` on a type without `DecEq`, `List.Sorted` written as a proposition, `Exists`), except a hypothesis of the form above.
- **`stitchwort check --fix [TARGETS]`** (SW-5443) applies the fixes the checker is certain of, checks again and repeats until none is left, a round changes nothing, or 5 rounds have been made (it says so, and a second run goes on); then prints each change as `fixed FILE:LINE: CODE: what it did` and what `check` still reports, and exits as `check` does on the files as they are left. TARGETS are files or namespaces of the project (`--project`), as for `check`; not `--std`, `--index`, `--only`, `--counterexamples` or the `--expand` options. The fixes are those `check --index` marks `certain` (the language server's quick fixes, `crates/driver/src/fixes.rs`) for an error, today: `import Std (Map)` for an unknown name that a library namespace gives (`E-UNKNOWN-NAME`); the missing arms of a `match`, one arm each with `?` for its body (`E-NONEXHAUSTIVE`; the or-pattern alternative is not taken); and `some` before a refutable `for` pattern (`E-FOR-REFUTABLE`). Never applied: a fix marked `check` (the nearest name for an unknown field, `E-UNKNOWN-FIELD`; `filterMap` to `map`, `W-MATCH-TOTAL`; `∀` moved before the colon, `W-THEOREM-FORALL`), the `@[allow]` offers, and a lint's fix even where `certain` (`stitchwort lint --fix` applies those, each tried first). Two fixes that touch the same text are not made together: the second waits for the next round. **`--dry-run`** prints the diff of the first round and writes nothing (later rounds need the files written, so the diagnostics shown are those before the fixes); **`--json`** prints `version`, `status`, `applied` (code, file, line, fix), `rounds`, `capped`, `files` (a diff each), `remaining` (the diagnostics still reported) and `exit`. Each round is a `check --index` of the targets in a child process. `crates/cli/tests/tools/check_fix.rs`.
- **`stitchwort check --timings[=all|N]`** prints to standard error, after the check, where the time went: a row per namespace (a cached one is marked `(cached)`), then the declarations checked, slowest first, with elaboration, kernel and total milliseconds, evaluation steps and term nodes (the `N` slowest, 20 without a value, or `all`; SW-4213). A `components:` line sums up the run: how many components of the project's namespaces were elaborated, and how many came from the check cache (proof records, definition records, and whole namespaces from their entry), so that an edit's rechecking can be seen at a glance. The same as `STITCHWORT_TIMINGS`, which also works on other commands.
- **`stitchwort check --only THEOREM`** (repeat the option, or separate names with commas) checks only the named theorems, by full name, in a project (SW-2310). The theorems of the namespaces named on the command line, each with every namespace under it as for `check` (SW-5310) (or, if none is, the namespaces of the names) that none of the named theorems needs, and no definition or test needs, are skipped: not elaborated, not checked, not entered in the check cache (a namespace with any skipped is neither read from nor written to it). What a theorem needs is found from the names written in the declarations, so it errs towards checking more: a theorem is kept if a kept declaration of the same namespace or of one that uses it writes a name with the same last segment. The namespaces those use are checked in full. The last line says `checked N of M theorems of the namespaces named: the other K were NOT checked` (M counts the theorems of the namespaces named; K is 0 when all were needed). A name that is not a theorem of a namespace being checked is `E-UNKNOWN-THEOREM`, reported for every such name of the batch at once, with a note that the other theorems named were not checked (SW-3596). It cannot be combined with `--index`, `--counterexamples` or a file. A skipped theorem's name is then unchecked, so a proof that needed it without writing its name fails rather than passing.
- **`stitchwort check --exact NAMESPACE...`** checks the namespaces named without the namespaces under them (plain `check NS` includes every `NS.X`), plus whatever they import, which is checked or comes from the check cache as always: an error in a sub-namespace that nothing named imports is not reported (SW-5592). The commit hook uses it for the edited file's own namespace. A project only: not with `--std`, `--only` or `--fix`.
- **`stitchwort check --counterexamples`** searches every theorem of the files or namespaces checked, its proof checked or not, with up to 10,000 inputs and 500 ms each (`--counterexample-budget 2s` for more time), prints a line for each theorem found false, `✗ name  counterexample: …`, then a count of the theorems found false, with none found (and how many of those on weak evidence, below), given up on (and how many of those because the hypotheses held in no case, below), inconclusive, and not applicable. It also prints, without `--verbose`, each theorem whose proof checked though no input made its hypotheses true: `! name  gave up: the hypotheses held in 0 of N cases (if they contradict each other, the theorem is vacuous)`, since a theorem with contradictory hypotheses proves nothing (T2 of [agentic-proving.md](research/agentic-proving.md)); not for one that concludes `Void` or a `Not`, which claims exactly that its hypotheses contradict each other. `--verbose` prints a line for every theorem: also `~ name  none in N cases (sizes up to k; evidence, not a proof)`, where k is the size of the largest input the hypotheses held for (SW-903); `~ name  none in N cases (evidence, not a proof), but the hypotheses held only for inputs up to size k of the m made: weak evidence, unless they allow no larger ones` when that is under a quarter of the largest made (`of up to k constructors of the m made` when it is their shape that stayed small: an increasing list held only short, though a list of one large number held); `- name  gave up (hypotheses true in M of N cases)` when they held in under one case in ten but some, `- name  inconclusive (ran out of steps)` and `- name  not applicable: …` (why it's out of scope). A counterexample to a theorem whose proof checked means something is wrong (an axiom it uses, the compiler, or the search), and is printed in full; any counterexample makes the command fail.
- **Trustworthy as a failing `test` is**: the statement runs on the fast runtime, and a counterexample is run again on the reference evaluator before it's shown.
- Examples: `examples/reject/counterexample-*.sw`, `examples/goals/counterexample-*.sw`. The design: [counterexample-search.md](proposals/counterexample-search.md).

### Auditing theorems, `stitchwort audit`

A theorem that checks can still be worth nothing: it may rest on an axiom you didn't mean to allow, use a lemma that is still `?`, or have hypotheses that contradict each other, so that it proves its conclusion only for inputs that don't exist. `theorem vacuous (n: Nat) (h: n + 1 = 0): n = 42 := arithmetic` checks. `stitchwort audit` reports on each of these, and is the check a proof lane runs before it reports and the merge gate runs (SW-912, D2040; stage 1 of T1 in [agentic-proving.md](research/agentic-proving.md)).

```
stitchwort audit                       # every theorem of the project
stitchwort audit Aoc.Year2024.Day06    # a namespace's theorems, and those under it
stitchwort audit Rogue.Proofs.renderCell Rogue.Proofs.clearHead   # theorems by full name
stitchwort audit proofs.sw [NAME...]   # a file's theorems, or the ones named in it
stitchwort audit Std.List              # the standard library's
stitchwort audit --coverage Std.List   # which definitions have theorems or tests
```

A file on its own is audited alone, with only the library. A source file of a project that starts with a `namespace` line is audited in the project instead (SW-6248): `stitchwort audit src/Proofs/Foo.sw` audits the namespace the file declares (every file of it, as files with one namespace are one module), so its imports of the project's other namespaces resolve; `NAME...` after it are theorems as written in the file, and only those are audited.

For each theorem:

- **Axioms** (fails): any axiom it depends on, through everything it uses, that isn't allowed, as `stitchwort axioms` finds them. The core has one axiom, `Quot.sound`, and by default it is allowed: it is part of the trusted base, as `propext`, `Quot.sound` and `Classical.choice` are Lean's. A project narrows the list in `stitchwort.yaml`, and `--allowed-axioms LIST` (comma-separated; `''` for none) overrides both:

  ```yaml
  audit:
    allowed-axioms: []
  ```

  A name in either that isn't an axiom is an error.
- **Open goals** (fails, never passes whatever `--allowed-axioms` says: an open goal isn't an axiom): the theorem has a `?`, or relies on one through what it uses (`status: assuming`: the kernel checked it assuming the goal holds), or can't be checked until one is filled (`status: unfinished`). Each is named with the place of its `?`, the first three and then "and N more":

  ```
  ✗ Demo.addComm
      fail: has an open goal (src/Demo/Demo.sw:3:46)
  ✗ Demo.rearrange
      fail: relies on an open goal: `addComm`'s (src/Demo/Demo.sw:3:46); checked assuming it holds
  ✗ Demo.halfOne
      fail: can't be checked until `half`'s goal (src/Demo/Demo.sw:11:17) is filled
  audited 3 theorems: 3 failed, 0 with warnings, 0 passed (2 rely on open goals, 1 not checked)
  ```

- **Errors** (fails; SW-2943). A project with errors is still audited: every theorem gets its verdict, and the run exits 1 whatever they are, with `(K errors in the project)` closing the summary line. A theorem with an error is `status: failed`; one that uses a declaration with an error and so can't be checked until it is fixed is `status: waiting`, with `error` (the `declaration` with the error, and its `file`, `line` and `column`) in the JSON, and `summary.errors` counts the project's. A theorem that doesn't touch an error still passes: the kernel checked it against final declarations only.

  ```
  ✗ A.doubleTwo
      fail: has an error (src/a.sw:9:36)
  ✗ A.twiceOne
      fail: can't be checked until `broken` is fixed (src/a.sw:5:29)
  audited 3 theorems: 2 failed, 0 with warnings, 1 passed (2 errors in the project)
  ```

  A theorem that relies on a declaration with an error, whose statement stands in for it (D3527), isn't waiting: it is `status: assuming`, with that declaration in `openGoals` (`kind: error`): ``relies on `doubleTwo`, which has an error (src/a.sw:9:36); checked assuming its statement``, or ``can't be checked until `broken` (src/a.sw:5:29) is fixed``.

- **Vacuous hypotheses** (warns): the counterexample search (above, but with up to 1,500 inputs and 2 s each as a backstop, `--counterexample-budget`, so that the warnings are the same from run to run unless a statement is slow to run) found no input that made every hypothesis true; when every input was thrown out on the same hypothesis, the warning names it. If they contradict each other, the theorem is vacuous. This is evidence, not proof: a narrow hypothesis (a list of exactly 50 elements, a monster at exactly the cell given) can hold for none of the inputs made, so read the statement. A theorem that concludes `Void` or a `Not` claims its hypotheses contradict each other, and isn't warned about. Generated declarations (`T.ext`, `f.eq…`) get no vacuity warning: the compiler wrote their hypotheses, so a random miss says nothing about them. A **witness** answers the warning: a checked theorem with no parameters whose proof is the warned theorem applied to arguments for all of its parameters and hypotheses (`theorem closesWordExample: isLayout ")" = False := closesWord ")" byComputing`). It shows the hypotheses hold together, so the theorem passes, and `--verbose` says `witness: NAME`. The rule is inferred from the proof term, not declared (no attribute): a theorem that merely mentions the warned one, or is itself generic, is no witness; any theorem of the loaded project or its imports can be one. `--no-search` skips the search.
- **Counterexample** (fails): the search found one to a theorem that checked, so an axiom it uses, the compiler or the search is wrong.

It prints a line for each theorem with a finding (`✗` fails, `!` warns; `--verbose`: every theorem, with its axioms and the search's verdict), then `audited N theorems: F failed, W with warnings, P passed`, with `(A rely on open goals, E rely on errors, U not checked)` after it when there are any (`rely on errors`: checked assuming the statement of a declaration with an error). The count before the colon is of theorems written in source; when the compiler generated lemmas too, the line names them apart: `audited N theorems and M generated lemmas: …` (singular `lemma` for one). `F`, `W` and `P` count every audited declaration, written and generated. `--json` prints one object instead, for agents: `version` (2), `ok`, `strict`, `allowed_axioms`, `searched`, `summary` (`theorems` and `generated`, the written and generated counts; `failed`, `warned` and `passed` over all; `assuming` and `unfinished`, how many theorems rely on open goals and how many wait for one; `errors`, the declarations with an error in what was loaded), and `theorems`, each with `name`, `generated` (whether the compiler made it), `status` (`checked`, `assuming`, `unfinished`, `waiting` or `failed`), `openGoals` (the `declaration`, `file`, `line`, `column` and `kind` of each gap it relies on or waits for: `goal` for an open goal, `error` for a declaration with an error, whose statement stands in for it), `axioms`, `search` (`verdict`, `line`, `tried`, `held`, `refutes`) and `findings` (`check`: `axioms`, `unfinished`, `failed`, `waiting`, `counterexample` or `vacuous`; `severity`: `fail` or `warn`; `message`). It exits with 1 if any theorem fails, or with `--strict` if any warns, or if the project has any error, or if the targets can't be loaded at all; 2 for a bad `--allowed-axioms`.

**What a program trusts, `stitchwort audit FILE` and `--trust`** (SW-7606). For a file with a `main`, the audit also answers "what can this program touch?", before the summary line:

```
What `main` trusts beyond the kernel (each explained by `--trust`):
  outside itself, it can do 8 things:
    IO.print, clock.now, clock.elapsed, clock.pause, file.read, file.write, file.list, file.info
  12 definitions run as the runtime's own code, not as written:
    Effect.bind, Effect.bindD, Effect.foldComp, Effect.lift, Effect.runPure, Nat.add, Nat.equal,
    Nat.toText, Text.append, Text.decEq, Text.splitList, Text.toList
```

The first list is everything the program can do outside itself: `IO`'s operations that it performs, and the host operations it reaches through `IO.host` (the clock, the environment, files, sockets), found from the definitions `main` reaches. It errs towards listing: an operation in a branch never taken is there, and a handler counts for every operation it has an arm for: the program above reads one file, and `Files.onDisk` brings all four of the disk's. A program with nothing in the list can print nothing and read nothing. A definition that calls `IO.host` with a name worked out at run time is named apart, since what it reaches can't be listed; nothing in the library does. The second list is the natives: definitions (of numbers, text, bytes, arrays and the running of abilities) that the runtime runs as code of its own for speed. Proofs are about the definition as written; that the runtime's code agrees with it is tested, not proved. `--trust` prints the explanation instead of the names: each operation with a line on what it does and the definition that reaches it (`net.listen  starts listening for connections on a port (in \`Net.real\`)`), and each native under its kind with where its definition is. `--json` has both as `trust`, a list with one object for each file (`file`, `operations` with `name`, `does` and `by`, `unnamed`, `natives` with `name`, `kind` and `at`). A file with no `main`, a project and the library get no such list.

**Proof coverage, `stitchwort audit --coverage NAMESPACE...`** (SW-5447; idea 8 of [agent-languages.md](research/agent-languages.md)) reports instead of auditing: for each definition written in the namespaces (and under them; the project's, outside the library, if none are named; `Std` or `Std.List` for the library, whose own tests count), whether it is

- `proved`: the **statement** of a theorem mentions it (the checked type: a name in the proof only doesn't count, and neither does a mention in another definition's body);
- `tested`: no theorem's statement does, but a `test`'s body or the statement of a theorem named `…Example` does;
- `untouched`: nothing does.

Types, instances, theorems, tests and what the compiler generates (equations, `T.ext`) are not counted. Only the named namespaces, those under them and what they import are searched for mentions, so name the namespace of the theorems or tests too (`Aoc.Year2020.Day01` covers its `.Spec`, `.Proofs` and `.Tests`). The output lists the definitions untouched first, then tested, then proved (by place within each), then a line of counts per namespace and a total:

```
untouched Cov.lonely (src/a.sw:9)
tested    Cov.triple (src/a.sw:5)
proved    Cov.double (src/a.sw:3)

Cov: 1 proved, 1 tested, 1 untouched
total: 1 proved, 1 tested, 1 untouched
```

`--json` prints `version` (1), `namespaces` and `total` (each `namespace`, `proved`, `tested`, `untouched`) and `definitions` (`name`, `level`, `file`, `line`) in the same order. It exits with 0 whatever the counts.

Lean's `lake comparator` checks a solution against a challenge: the same statements, axioms from an allowlist, and the kernel's acceptance on replay. `audit` stage 1 does the second, and has the third through `check`; the same-statement check (`--base REV`, `--challenge FILE`) is stage 2, and changes to the program and instances a proof-only change shouldn't touch are stage 3. The vacuity warning has no counterpart in the comparator.

### Lemma search, `stitchwort search`

`stitchwort search` finds the theorems, functions and constructors whose type has a given shape, in the standard library and the project (or a file), so a lemma std already has isn't missed or proved again (SW-915; the design and its measurements: [search.md](proposals/search.md)).

```
stitchwort search 'List.length ((_: List _) ++ _) = _'      # a statement's shape
stitchwort search 'Nat → List _ → List _'                   # a function's type
stitchwort search '[auto eq: DecEq ?a] → (x: ?a) → (x == x) = True'  # `[auto]` and implicit binders work
stitchwort search --rewrite 'List.map (List.map _ _) _'     # lemmas to rewrite this with
stitchwort search '"compare", Ord.compare ?x ?x = _'        # name contains "compare", and a pattern
stitchwort search 'Shape.scale _ _ = _' --project ../shop   # another project
stitchwort search 'List.length (twice _) = _' proofs.sw     # with a file instead of the project
```

```
$ stitchwort search 'List.length ((_: List _) ++ _) = _'
4 matches for  List.length ((_: List _) ++ _) = _

lengthAppend : [a: Type] → (xs: List a) → (ys: List a) → List.length (List.append xs ys) = List.length xs + List.length ys  theorem  Std.List  std/List/Lemmas.sw:5

lengthSnoc : [a: Type] → (xs: List a) → (x: a) → List.length (List.append xs [x]) = Succ (List.length xs)  theorem  Std.List  std/List/Lemmas.sw:888

dropAppendLength : [a: Type] → (xs: List a) → (ys: List a) → (k: Nat) → List.length xs = k → List.drop (List.append xs ys) k = ys  theorem  Std.List  std/List/SortLemmas.sw:226

takeAppendLength : [a: Type] → (xs: List a) → (ys: List a) → (k: Nat) → List.length xs = k → List.take (List.append xs ys) k = xs  theorem  Std.List  std/List/SortLemmas.sw:223
    `List.takeAppend` and `List.dropAppend` at a count known to be the first list's length.
```

**The text output** (SW-4936, D3763) is one entry per result, in rank order, with a blank line between them: the short name in bold, ` : `, and the type; then, after two spaces (right-aligned when stdout is a terminal, and on a line of its own below when the terminal is too narrow), the result's kind if it isn't a plain definition (`theorem`, `open theorem`, `generated theorem`, `constructor`), its namespace, and the file and line, relative to the project's root, or `std/…` for the library. A result whose declaration has a doc (above) gets one more line, indented, its summary: `stitchwort search '"filterMap"' --definitions` ends

```
filterMap : [a: Type] → [e: Effect.Effects] → [div: Effect.Divergence] → [b: Type] → List a → (a → {e} Option b) → {e} List b  Std.List  std/List/Toolkit.sw:204
    Keeps the `Some` results, in order.
```

The top line is `N matches for  QUERY`, and a `--limit` cut ends with `showing N (--limit N for more)`. The relaxed pass's warning (below) follows. The relation, place, equation and import line of a result are in `--json` only, not the text (no entry says how a result matched, or what to import). The text is coloured when stdout is a terminal and `NO_COLOR` isn't set (`--color always` and `never` decide it, `--theme` picks dark or light): the name, the type's names, an ability's names inside `{ }`, its punctuation and arrows, the location and the doc each in a colour of the REPL's palette; piped, the same layout carries no escape codes. `--at` prints its own layout (below).

The summary is shown, never matched: no query finds a result by the words of its doc. A constructor has none, since its location is its type's. With only `"text"` parts, a result whose name is the text (the last component for `"filterMap"`, the whole name at a dot for `"List.filterMap"`) comes first (D2154); it used to come last, behind the theorems about it. To read what a name does, rather than find it, use [`stitchwort doc`](#what-a-declaration-does-stitchwort-doc).

**Open theorems** (SW-2839). A theorem whose own proof has an open goal `?` is usable (an assumption to what cites it, [Goals](#goals-)), so search lists it, as an `open theorem` in the text output and `"open": true` in the JSON (absent for the others). It ranks after the finished matches of equal fit (relation, place, specificity, premises and size), so a finished theorem of the same shape comes first and an open one with a closer fit still comes before a looser finished one. A theorem that merely cites an open one isn't an open theorem; it is unfinished too and isn't listed.

**The query** is parts separated by commas (a comma inside brackets or quotes doesn't separate):

- **A pattern** (at most one): an expression or a type, elaborated in the scope below. `_` is any term; `?x` is a named hole, the same term at each `?x`, also under the pattern's own arrows (`(?a: Nat) ≤ ?b → ?b ≤ ?c → ?a ≤ ?c` finds `Nat.leTrans`); a lowercase name that means nothing in scope is a named hole too, so a goal can be pasted as it is printed. A leading `⊢` (or `|-`) matches conclusions only. A pattern that is only a hole (`_`, `?x`) is refused, and so is one that computes to a hole, which the error says (`List.drop _ 0` is its list argument `_`). An operator whose meaning depends on its operands' type, with nothing in its group saying it (`_ ++ _`: lists or texts; `_ + _`, `_ < _`: `Nat`, which is what it defaults to, or `Int`), is tried each way, and the results merged: the JSON's `query.resolutions` lists the readings searched. A reading what surrounds it rules out doesn't elaborate and isn't searched: in `List.length (_ ++ _) = _`, `++` joins lists.
- **A name on its own** (`List.length`, `Ord`): the type must mention it.
- **`"text"`**: the full name must contain it.

**What is searched**: every theorem, definition and constructor of the library (loaded whole, through the check cache: below, "The first search") and of the project found from the folder you're in (or `--project DIR`), or of `FILE` instead of the project. A pattern sees the project's names as `import N (..)` brings them and the library's namespaces as `import Std (List, Map, …)` does, leaving out any the project's names already give a meaning, so a name means what it means in the project's code: a project's own `Pair` or `length` is the project's, and `Std.Pair` is the library's (SW-4951); with a file, it sees names as the file does, the library's namespaces added the same way. A project or file that doesn't check is reported in one line (how many errors, and the first; `stitchwort check` shows them all), and what checked is searched. Declarations with an open `?` aren't searched. Hidden unless `--all`: generated helpers (a `%` in the name) and the library's `…Example` theorems. `--theorems`, `--definitions` and `--constructors` narrow to those kinds (any of them together); the text marks each result that isn't a definition. `--in NAMESPACE` (repeatable) narrows to the declarations in that namespace or one inside it, written in full (`--in Std.List`, `--in Aoc.Year2021.Day16`); one that holds nothing gives a warning. An interface's law (a field whose type is a proposition, `Ord.flip`) is a `theorem`, and so is a generated `T.ext`.

**Conjuncts**: a theorem whose conclusion is a conjunction, written (`A ∧ B`) or a call of a definition whose body is one (`Graph.distancesShortest`'s `Graph.Shortest graph sources (graph.distances (numbering := numbering) sources)`), is also searched as each conjunct, nested ones too (to eight deep), where its body writes them as a conjunction (a conjunct that is a call of another definition isn't unfolded): the result is the theorem's name with `conjunct` (`left`, `right.left`), shown as `Std.Graph.distancesShortest (its left conjunct)`, with the conjunct's type, to take with `(Graph.distancesShortest …).left`. A theorem whose conclusion is a record of proofs (a `Prop` record whose fields' statements don't mention one another, D3782) is searched as each field the same way, and a field may itself be a conjunction or a record: the `conjunct` is the field's name (`withinBound`, or `right.withinBound` below an `∧`), `field` is also given when the last step is a field, and it shows as `(its withinBound field)`, to take with `(found s n r e).withinBound`. It ranks after declarations that match as well.

**Where a pattern matches**: the pattern is unified, two ways, with each candidate's type, its parameters opened as unknowns, without unfolding definitions first (calls are compared by their arguments, then unfolded if they differ). Each match has a **place**: `whole` (a function-type pattern against the whole type), `reordered` (its parameters matched by the candidate's in any order, the candidate having perhaps more: `Ord.compare ?x ?y = Equal → ?x = ?y` is `Ord.equal`'s after its `x` and `y`), `conclusion`, `premise`, or `subterm` (a call inside with the pattern's head); with `--rewrite` only `left` and `right`, the two sides of a conclusion stated as `=` or as `Iff`, with `equation` `eq` or `iff`. A conditional equation (`m ≤ n → Nat.min m n = m`) is a rewrite result too, its premises left open and counted in `premises`. A target of another type than the pattern's isn't tried. A target that is one of the candidate's variables (`(p: Prop) (h: p): p`) matches anything, and isn't tried; one applied to arguments (`p k`) is tried, and ranks last.

**The relation** says how the two met: `instance` (the candidate instantiates to the pattern: only its variables took structure), `generalisation` (the pattern's named holes took structure from the candidate), `commonInstance` (both did: the weakest). A written `_` may take any structure without lowering the relation; a named hole may not. Results are ranked by whether a candidate's variable absorbed the whole pattern (a lemma ending in `p x`, a computation type `{row} a`: last, whatever its relation), then relation, place, how much the candidate's variables took (`absorbed`), how many holes took structure (`instantiated`), `premises`, the type's size, then the name.

**The filter and the relaxed pass**: a candidate is compared only if its type names every definition and data type the pattern names (`"searchTier": "filtered"`). If that finds nothing, every candidate is compared, and the results say `relaxed` with a warning: read them as weaker. For a pattern with premises (a function type), that pass still asks for a definition the pattern names (or, if it names none, a data type), and doesn't list a candidate whose own variable took the whole pattern: such patterns otherwise list `Exists.map` and `Quot.funext`, which fit nearly anything through their higher-order variables (SW-935). A conclusion pattern keeps the whole pass, since the lemma that proves a goal often names nothing the goal does. A pattern that names nothing is searched unfiltered from the start (`unfiltered`).

**Other ways of writing the same statement** (SW-2186): a pattern whose `==` the elaborator resolved to a type's own function also passes the filter for lemmas stated with what the function's field computes to (`((?n: Nat) == ?n) = True` finds `Nat.equalRefl`, stated with `Nat.equal n n`); a premise `A ↔ B` also matches the two premises `A → B` and `B → A` (`Bool.eqOf`). When the filtered pass finds nothing, before the relaxed pass, a conclusion `A ∧ B` is searched a side at a time (each side under the pattern's premises; a lemma for each side proves it with `Both`), and a conclusion `a = b` as `b = a` (use the lemma with `.flipped`), still filtered, with the warning "nothing matched the pattern as written, so the same statement was searched written other ways: …"; the relaxed pass, if it runs, compares these forms too.

**Abilities in a pattern** (D3765, [search-open-abilities.md](proposals/search-open-abilities.md)): a pattern's row is written as a type's is, with `_` where you don't know the abilities. `{_}` is any row: none (a pure `() → Int`), any abilities, and `Partial`, so `search '() → {_} Int'` finds `Std.Parse.int`, `() → {Parse Char} Int`. `{e}` or `{?e}` is a named row, the same at each place it is written. `{Parse _ | _}` is `Parse` and maybe more, as a type writes `{Parse Char | e}`; a closed row (`{Parse _}`) is exact. A pattern may start with its row, a computation type on its own (`search '{Parse _ | _} Int'`): search reads its pattern as a result type, so a leading `{…}` is a row unless it is a record literal or update (`{ p | x = 3 }.x = 3`), as in a theorem's statement. Rows are compared as sets, in any order, and after the place, a result whose row took fewer abilities beyond those written ranks first (`Partial` counts as one; `"abilitiesTaken"` in the JSON). A named row that took abilities makes the match a `generalisation`. A pattern without braces is pure, as `A → B` is in code: a hole doesn't take abilities for an arrow it is the result of (`?r` in `Doc → ?r` isn't `{Tick} Nat`), though it may become an arrow that performs them (`Nat → {Tick} Nat`), and a candidate's own row variable may be the empty row (`List.filter` for `List ?a → (?a → Bool) → List ?a`; SW-6457). When it finds nothing filtered, it is searched again with `{_}` on each arrow's result, before the relaxed pass, and says so (`"searchTier": "openAbilities"`, with the warning "nothing pure matched, so the results' abilities were left open, as `() → {_} Int` does"). Spellings from other languages are refused with a pointer: `{Parse _, _}` (`E-SEARCH-PATTERN`: write the rest after `|`), `_ Int` (`E-NOT-A-TYPE`, with a note that abilities go in braces: `{_} Int`); and `_` in a program's row is `E-ABILITY` ("only for search patterns").

**Interfaces**: a pattern with an interface method at a known type (`Ord.compare (?x: Nat) ?x = _`) is searched twice, as resolved (`Nat.compareSelf`) and with the instance a hole (the generic `Ord.compareSelf`); a result found both ways is listed once, and `via` says which found it.

Each result prints its name, kind, relation and place; its type; and where it is declared, with the import line that brings it into scope. Ten are shown (`--limit N`). **Exit status**: 0 with results, 1 with none, 2 if the query doesn't parse or elaborate.

**`--json`** prints one object, the contract's version 1 (a field that changes meaning or goes changes the version; new fields don't):

```json
{"version": 1,
 "query": {"text": "List.length (twice _) = _", "elaborated": "List.length (twice ?1) = ?2",
           "names": [], "mentions": [], "holes": [], "rewrite": false,
           "kinds": ["theorem", "definition", "constructor"]},
 "searchTier": "filtered",
 "results": [
   {"name": "Main.twiceLength", "kind": "theorem",
    "type": "(xs: List Nat) → List.length (twice xs) = List.length xs + List.length xs",
    "file": "a.sw", "line": 5, "summary": null, "import": null,
    "relation": "instance", "place": "conclusion",
    "absorbed": 0, "instantiated": 1, "premises": 0, "size": 25}],
 "total": 1,
 "budget": {"candidates": 3609, "compared": 1, "outOfBudget": 0, "truncated": false,
            "exhausted": true, "internalErrors": 0},
 "warnings": []}
```

- `kind`: `theorem`, `definition` or `constructor`. `import`: the line to add, or `null` for the file's own declarations. `conjunct`: only for a conjunct or a record field (above); `field`: only when the last step is a record field.
- `summary`: the first sentence of the declaration's doc (above), or `null`; always present. It was added without a version change, as the contract says.
- `relation`, `place`: as above; absent without a pattern. `equation`: only with `--rewrite`. `via`: only for a pattern searched twice (`resolved`, `generic`).
- `abilitiesTaken`: how many abilities a pattern's open rows (`{_}`, `{A | _}`) took beyond those written, `Partial` counting as one; absent when none. `searchTier` is `openAbilities` when a pattern without braces found nothing pure (above).
- `budget`: the declarations searched, the comparisons made, those that ran out of their step budget (200,000 steps each: a match there may have been missed, and a warning says so, naming the declarations; the text prints it only if one of them isn't the library's, since nothing can be done about the library's own: usually std's `Float.Theory` lemmas about `magUnits 9218868437227405311`, whose own statements compute too far to compare with any `Nat` sum), whether `--limit` cut the results, whether every candidate was compared (always, in this stage), and comparisons that failed with an internal error (counted as no match; there should be none).
- An error prints `{"ok": false, "version": 1, "error": {"code": …, "message": …}}` and exits with 2.
- `query.resolutions`: only for a pattern searched in more than one reading (above), each as elaborated, `elaborated` first.

**The first search** in a folder is slow, and says so: `search` loads every library file, where `check` loads only the ones a program uses, so until they are all in the check cache they are checked from source, a minute or more (several on a busy machine) against a second or two afterwards. Before it starts, standard error gets one line, `note: checking the standard library before searching it: this can take a minute or more, once for this folder and this build of stitchwort (the result is kept in /home/you/shop/.stitchwort/cache)`. Each file's entry is written as it is checked (`check/` in the cache directory: `.stitchwort/cache` in the project's folder, or in the folder you run it from for a file; `--cache-dir` names another), so an interrupted first search isn't lost. The entries are this build's alone: a new `stitchwort`, another project's folder, a deleted cache or `--no-cache` means checking again, and the note again; a search that finds every file's entry prints nothing. `search --at` and `--duplicates` do the same.

**Restatements, `search --duplicates NAMESPACE`** (SW-2185; Isabelle's `solve_direct`): instead of a query, for each theorem of the namespace (and under it), the library's lemmas, and the project's outside the namespace, that already state it. Run it in a project (the namespace and what it uses are loaded), or with a file (`search --duplicates Probe probe.sw`). One search per theorem, with its statement as the pattern: its leading `{implicit}` parameters are holes, the rest as written, compared with each lemma's whole statement only (no premise or call inside another lemma, no conjunct, nothing reordered). A lemma counts when it is finished, at least as general as the theorem (the `instance` relation) and not a bare variable. Nothing is proved or checked beyond that comparison (unification under the search's step budget; a comparison that runs out of it is counted in a warning). Text output, a theorem and its lemmas, then a total; `--json` gives `{version, namespace, theorems, lemmas, duplicates: [{theorem, file, line, lemmas: [as a result]}], outOfBudget}`. It exits 0 whatever it finds, 2 if the namespace has no theorem.

```
$ stitchwort search --duplicates Aoc.Year2021.Day03
Aoc.Year2021.Day03.Proofs.getAfterPrefix  src/Aoc/Year2021/Day03/Proofs/Proofs.sw:100
  restates Aoc.Common.Proofs.Bits.getAppendWidth : ∀ (number prefix: Aoc.Common.Bits) => … = number.first  src/Aoc/Common/Proofs/Bits.sw:39
1 of 21 theorems in Aoc.Year2021.Day03 restates an existing lemma (compared with 8263 lemmas)
```

**The query log**: `--log FILE`, or the environment variable `STITCHWORT_SEARCH_LOG=FILE`, appends one line of JSON per search to the file (the folder must exist; a log that can't be written is a warning): `log` (the format's version, 2), `event` (`"search"`), `time` (seconds since 1970), `ms` (how long it took), `query`, `elaborated` (each reading), `options` (with `in`), `scope`, `searchTier`, `total`, `results` (each shown, with `rank`, `name`, `kind`, `relation`, `place`) and `budget`; or `error` (`code`, `message`) for a query refused. New fields and events may be added (the lemma a proof then used); a reader skips what it doesn't know. Nothing personal is written: no folder names (version 1's `cwd` is gone), and a file's path is relative to the folder the command ran in, or its name alone if it is outside it. The log is a local file; nothing is sent anywhere. It is for measuring what agents look for, and tuning the ranking from it (stage 3 of [search.md](proposals/search.md)).

**In the editor** ([editor-type-search.md](proposals/editor-type-search.md), stage 1): VS Code's "Stitchwort: Search by Type…" (no default key) runs this search from the file you're in, as you type: 200 ms after typing stops, only the newest query (one running and one waiting at most; a newer one cancels the one running, which stops between candidates). It goes through the language server's `stitchwort/search` request, `{textDocument: {uri}, query, limit?, rewrite?}` (`limit` 50 by default), which answers `--json`'s report with each result's `short` (the last part of its name), `namespace`, `location` (`{uri, range}`, as go to definition gives), `insertText` (the name as the file can write it once the import is there: `List.filterMap` with `import Std (List)`, its own namespace's names alone) and `additionalTextEdits` (the import, as the quick fix "Add `import …`" adds it, or none when the file has it); a query that doesn't parse or elaborate answers `{version, error: {code, message}}`, and a superseded or cancelled one null (or `RequestCancelled`). Its scope is the file as the editor has it, unsaved text included: a file on its own sees names as the file does (the file's declarations need no import), and a file of a project as `search --at` reads one, except that only the namespaces the file's uses (directly or not) are loaded with it, not the project's others. Enter writes the name at the cursor with its import, in one edit; started on a `?` the query is its goal (`⊢ …`) and the name replaces the `?`; on a selected expression, its type.

### What closes this `?`, `stitchwort search --at`

`stitchwort search --at FILE:LINE[:COL]` reads the goal at the `?` there (`--at FILE --goal N` for the file's N-th goal, in source order; with neither a line nor `--goal`, the first) and lists what closes it: lemmas applied to it, with the proof to write in place of the `?`, every one checked by the kernel; then those that apply leaving goals; then rewrites (stage 2 of [search.md](proposals/search.md)).

```
$ stitchwort search --at chain.sw:5
goal 1 at chain.sw:5:73
  a: Nat
  b: Nat
  c: Nat
  h1: a ≤ b
  h2: b ≤ c
  ⊢ a ≤ c

arithmetic alone closes it (checked by the kernel)

closes it (checked by the kernel):
 1. Nat.leTrans a b c h1 h2  [withHypotheses]
    Std.Nat.leTrans  std/core/Division.sw:41  (import Std (Nat))
 …
applies, leaving goals:
 1. Nat.leOfEq a c ?
    Std.Nat.leOfEq  std/Nat/Arith.sw:96  (import Std (Nat))
    leaves ⊢ a = c
 …
```

- **The goal** is the one the elaborator had at the `?`, its terms, not its printed text read back (SW-989): so a goal is searched whatever its printed form, with a hypothesis printed before the pattern variable it mentions (after a `match` on a constructor), a `x✝` name, a lifted `f.%match1`, a record as a constructor's argument, or a lambda whose binder the printer named like a variable in scope. A variable a proof can't name (`x✝`, a compiler-made one) is in the context but never written in a proof.
- **How**: the goal's hypotheses become fixed variables (a lemma's own variables take the goal's terms, never the other way: `instance` matches only), and the target is searched as a conclusion over every theorem and constructor of the library and the file (and definitions, for a goal that isn't a proposition), without the filter, since a lemma that fits a goal names fewer things than the goal does. A target that starts with arrows (`(n: Nat) → …`) has its variables introduced: each proof starts `n => …`. For each of the first 50 matches (`--candidates N`), those whose conclusion names more definitions first (`List.count xs p ≤ List.count xs q` before `b = True`, which every `≤` on `Nat` also fits), then in the order `search` ranks them, each premise (an explicit parameter whose type is a proposition) is filled with a hypothesis whose type fits, else left `?`; each `?` left is tried with `byComputing`, `arithmetic`, `algebra`, `cases` and `byDecision`. An equation is also searched the other way round: a lemma that fits it so is suggested as `(L …).flipped`. An argument nothing solved that only premises mention (`List.distinctFlatMap`'s `key`, `List.memFlatMapIntro`'s `x`) is written `_`, and where that can't be worked out, `?` for you to give, if the lemma's conclusion names a definition inside its relation (`List.Distinct (List.flatMap xs f)`, not `a ≤ c`); such a suggestion leaves goals, and is listed after the others.
- **Checked**: every proof is elaborated at the goal (its hypotheses bound as they are at the `?`) in a session with only the file loaded, as it is once pasted, and, with no `?` left, checked by the kernel. Nothing is listed as closing the goal unless the kernel accepted it.
- **The classes**: `exact` (the lemma applied to the goal's terms), `withHypotheses` (premises filled with hypotheses), `afterObligations` (premises closed by `byComputing`, `arithmetic`, `algebra`, `cases` or `byDecision`, each listed; also a rewrite after which `byComputing`, `arithmetic` or `cases` closes the goal, unless that closer closes it alone), and `applicable` (it applies, leaving goals, each listed; checked by the kernel with those goals as hypotheses when they can be written so, else only elaborated). `tactics` lists the closers that close the goal on their own. A hypothesis that is the goal is a `withHypotheses` suggestion of its own (its `kind` is `hypothesis`). An `applicable` suggestion that leaves the goal itself (`Bool.canonicalTrue … ?`) isn't listed. A lemma whose conclusion names nothing (`Eq.flipped`'s `b = a`, `Nat.succInjective`'s `m = n`) fits nearly any goal, so it is listed only if it closes it.
- **Rewrites**: each call in the target against the sides of every equation and `Iff` that names its head: `rewrite L … then ?` (or `rewrite <- …`), with the goal it leaves, checked, and whether `byComputing`, `arithmetic` or `cases` then closes it. Each hypothesis that is an equation or an `Iff` is tried too, each way (`rewrite <- h then ?`); its `name` is the hypothesis's. When none of those closers closes what a hypothesis's rewrite leaves, that goal is searched again for a lemma that closes it with nothing left open: `rewrite <- h then List.takeAppend xs ys`, a `withHypotheses` suggestion (at most three a rewrite).
- **The induction hypothesis**: in a declaration that is recursive (equations on `Succ n`, `Cons x rest`), calls of the declaration itself on a structurally smaller argument are tried: a variable of the goal inside a constructor of what a parameter stands for at the goal (`n` of `Succ n`, `rest` of `Cons x rest`), the other arguments as at the goal (premises filled from hypotheses) or solved by matching a side of the declaration's equation against a call of the target (`dyAfter n (step probe)`). Each is checked with the declaration bound at the goal as a hypothesis of its type: alone, as `arithmetic [call]`, and as a rewrite (then `byComputing`, `arithmetic` or `cases`). What closes is marked `inductionHypothesis` and says that termination is checked once the proof is pasted: in a project's file it is (each closing suggestion is pasted and the namespace checked again); in a file on its own nothing checks it, so `checked` is `elaborated`. When nothing using it closes the goal, the calls are listed (`inductionHypotheses`), for a closer to use.
- **Scope**: a file on its own is read as `check FILE` sees it. **A file of a project** (the project found from the file's folder up, or `--project DIR`; the file must be under its source folders) is read in the project, from wherever you run it: `stitchwort search --at src/Aoc/Year2021/Day02/Proofs/Proofs.sw:35`. The goal is read in the file's namespace, with that file's imports (`import P (S)`, `import M (x as y)`); the candidates are the library's and the project's declarations, except the declaration being proved and whatever uses it (they aren't finished), and the namespaces that use the file's, which it can't import. The project's namespaces load through its check cache (`.stitchwort/cache`), so on a warm cache a goal of the AoC project takes about 2 s; the first run after a change checks what changed, as `check` would.
- **Names**: the proofs name things as the file can write them: a library or project declaration it doesn't import by its full name (`Shop.Spec.doubleSwap a b`), one it imports by its short name or alias, its own namespace's by their own; `import` says what would let it write a shorter name (none for its own namespace). The tactics too: `Std.byDecision` unless the file has `import Std (byDecision)`.
- **Checked in the file** (a project's file): each closing suggestion shown, and each tactic, is also pasted in place of the `?` (in brackets where the `?` is an argument) and the file's namespace checked again, the rest of the project as it was; one that leaves an error there or doesn't close the goal is dropped, with a warning saying why (in the text, one line for all of them: `2 suggestions closed the goal as it stands but not written in the file, so aren't listed (--json says why)`). Each such check checks the namespace again, seconds for one of heavy proofs, so they have a `--time` of their own: past it, after the first, the rest aren't listed, and a warning says how many. The JSON's `budget.inFile` counts them (`checked`, `rejected`, and `unchecked` if any).
- **`--in NAMESPACE`** limits the candidates as for `search`; the induction hypothesis and the goal's hypotheses are tried regardless.
- **Limits**: 50 candidates, three ways of filling each one's premises, 10 s for the search and checking (`--time 30s`; a check already started finishes); the JSON's `budget` says whether more matched than were tried (`truncated`) and whether the time ran out (`exhausted: false`). `--limit N` (10) of each list are shown.
- **Warnings**: the text prints, after its totals line, only what you can act on: each names the flag that changes it (`--time`, `--lemmas`, `--in`) or says something about the answers shown. That more declarations matched than were tried is in the totals line itself (`tried 50 of 116 matching declarations (--candidates N for more)`). A comparison that ran out of its steps (as for `search`, above) is printed only if a declaration it names isn't the library's: the steps are fixed and the library's statements aren't yours to change, and nearly every goal about `≤` on `Nat` has a few (std's `Float.Theory` lemmas). The JSON's `warnings` has every one, and `budget.outOfBudget` their count.
- **Exit status**: 0 if something closes the goal, 1 if nothing does (what applies and the rewrites are still listed), 2 if there is no goal there, or (rarely, now that the goal's terms are searched) the elaborator kept no such goal and its printed statement doesn't read back (`E-SEARCH-AT`).
- **`--json`**: `version` (1), `goal` (`file`, `line`, `column`, `index`, `hypotheses` with `name` and `type`, `target`, `introduced`), `tactics` (each as the file writes it), `results` (each `class`, `proof`, `name`, `kind`, `type`, `file`, `line`, `import`, `checked`: `kernel` or `elaborated`, `obligations` with `target` and `closer`, `goals` with `target` and `lemma`, `searchRank`, and when they apply `inductionHypothesis: true`, `conjunct` and `field`), `rewrites` (each `proof`, `name`, `at`, `direction`: `leftToRight` or `rightToLeft`, `equation`, `goal`, `closes`, `checked`, `inductionHypothesis`), `inductionHypotheses` (when listed, above), `total` (`closing`, `applicable`, `rewrites`), `budget` (`candidates`, `matched`, `tried`, `maxCandidates`, `checks`, `truncated`, `exhausted`, `outOfBudget`, `internalErrors`, and in a project's file `inFile` with `checked` and `rejected`) and `warnings`. With `--log`, each `--at` search appends a line with `event: "at"`.
- **The simplest first** (`--simplest-first`; always in the editor, SW-2966): before any search, the closers are tried one at a time, cheapest first: `byComputing`; a hypothesis that is exactly the goal; `byDecision`; `arithmetic`; `algebra`; and `cases`, only where a hypothesis is an equation (one that rules the case out, `h: False = True`). Each is elaborated and kernel-checked, within 0.5 s (2 s for all). The first that closes the goal is the whole answer (`"simplest": "byComputing"` in the JSON, one entry in `tactics`, or one `withHypotheses` result): the search for lemmas doesn't run, so it comes back in about the time of reading the goal. Only when none closes it does the full search run, as described above, without trying those closers again. The ladder is `LADDER` in `crates/driver/src/search_at.rs`.
- **When a tactic closes the goal** (SW-952; the CLI's default, `--lemmas` turns it off): the full search still runs and the tactics lead (`arithmetic, cases, Std.byDecision alone closes it`), but under them only a hypothesis that is the goal and at most three closing lemmas of std or the goal's own namespace (or one beside it) are listed, with no `applicable` ones and no rewrites, and a warning says so. Lemmas of other namespaces of the project are dropped there. With `--lemmas`, or where no tactic closes the goal, everything is listed; within a class a lemma of the goal's own namespace, or one beside it (the same parent namespace, or one the file's is in), comes first, then std's, then another namespace of the project's (an `exact` one from there still outranks an `afterObligations` one from std). The totals (`12 closing, …`) count everything found.
- **In the editor**: the language server's code actions at a `?` answer at once and never search: the splits, and "Search for a proof" (when `stitchwort.proofSearch.enabled`). Picking it runs the search (the time limit is `stitchwort.proofSearch.timeLimitMs`) through the command `stitchwort.searchProof` (arguments: `{uri, range}` of the `?`), which answers `{version, range, proofs: [{title, newText}], timeLimitMs}` with the simplest proof alone when one of the ladder below closes the goal, else the top three closing proofs (and a tactic that closes it alone), best first, or null if the text changed meanwhile; with several the editor lets you pick one, and with exactly one it inserts it without asking (D3532, with a "Proved by `byComputing`" notice); either way the `?` is replaced only if it is still there. It works in a file on its own or in a project's file; in a project it reads the editor's text of the project's open files, saved or not (D3519).

### `include`

`include "path"` is a `Text` with the contents of a file, read when the program is checked: `(include "../../../../../inputs/2025/day04.txt").lines` is the lines of a puzzle input. The path is a literal in quotes, written like an argument (put it in brackets before a `.`, as above).

- **Relative to the file that has the `include`**, with `/` between names, `..` for the folder above, whatever folder `stitchwort` runs from. It must stay inside the project folder (for a file run on its own, the file's folder); a path above it, or an absolute one, is `E-INCLUDE-OUTSIDE`.
- **The contents are what is hashed, not the path.** The text becomes a literal in the definition, so editing the file reruns exactly the tests that use it, and moving or renaming it, with the same text, changes nothing. Tests in `aoc/src/Aoc/Year2025/DayNN/Tests/Input.sw` use it to check each day's answers on the committed puzzle input.
- **Errors.** `E-INCLUDE-MISSING` names the file tried (from the project folder); `E-INCLUDE-NOT-TEXT` is a file that isn't UTF-8; `E-INCLUDE-OUTSIDE` includes a path that leaves the project folder, by `..` or through a symlink; `E-INCLUDE-UNAVAILABLE` is anywhere there are no files to read: a single file in the playground (its projects read the bundled files).
- The text is one compact literal like any other, so a 20 KB input costs no more to check or hash than a 20 KB string.

### `&&`, `||` and `not`

Each has two readings, chosen by what's expected, the way `if c` chooses:

- **Where a proposition is expected** (a type: a signature, `if h: …`, an `auto` argument) they're the propositions `And a b`, `Or a b` and `Not a`, whatever their operands are: which reading applies is decided by the position, never by the operands' types (D3486). Each operand is a proposition, and a `Bool` operand `b` is read as `b = True` on its own ([A `Bool` as a proposition](#a-bool-as-a-proposition)), so `a ∧ b` on two `Bool`s is `a = True ∧ b = True`. The test fact about the `Bool` `a && b` is written with its `= True`, `(a && b) = True`: the left of `=` isn't a proposition position, so there `&&` is the test. `if h: x < y && y < z` gives `h: x < y ∧ y < z` in the `then` branch and `h: ¬(x < y ∧ y < z)` in the `else` branch. The `else` branch of `if h: p || q` holds `h: ¬(p ∨ q)`, which `auto` reads as `¬p` and `¬q`, so it knows that neither holds, as the `then` branch of `if h: p && q` knows both. The library's `Decidable.andThen`, `Decidable.orElse` and `Decidable.not` decide them from decisions of each side. The right side's is made only if it's needed, so `if h: p && q` skips `q` when `p` is false, and `if h: p || q` when `p` holds, as the conditions without the name do. (`Decidable.and` and `Decidable.or` combine two decisions you already have.) `And.left`, `And.right` and `Or.neither` take them apart. Two more propositions are in the library (`Iff` in the core, `import Std (Exists)`), written with operators of their own ([Logic notation](#logic-notation-in--and-exists)): `p <-> q` is `Iff p q`, a record of `forward: p -> q` and `backward: q -> p` (`h.forward x`; `Iff.refl`, `Iff.symm`, `Iff.trans`), decided by `Decidable.iff` when both sides are (its test is whether theirs agree, so `byDecision` proves `(Up == Up) = True ↔ Up = Up ∨ Up = Down`; `examples/accept/decide-iff.sw`), and `exists (x: a) => P` is `Exists a ((x: a) => P)`, which says some `x: a` satisfies `P` (`exists (n: Nat) => n * n = 49`), built as `Witness x proof` and taken apart with `Exists.elim` or a `match` whose result is a proposition. Taking the witness out as data is `E-PROP-ELIM` (`examples/reject/exists-witness-to-data.sw`), as for any proposition with a data field.
- **Otherwise** (a `Bool` expected, as in a `def …: Bool`, a test or `if c`, or nothing known, as in `let`) it's a `Bool`, and **each operand is a condition, as `if` takes one**: a `Bool`, or failing that a proposition with a decision procedure, decided. So `x < y && y < z`, `flag && x < 3` and `not (x < y)` are all `Bool`s, and a `Bool` operand means what it always has. `a && b` is `if a then b else False` and `a \|\| b` is `if a then True else b`: `b` isn't evaluated when `a` decides the answer, and when `b` performs operations, they're performed only if `b` is evaluated. Operations in `a` are performed first. With nothing expected, if the `Bool` reading fails, the proposition reading is tried, with everything the first try did undone; if that fails too, the `Bool` reading's error is reported (`E-AUTO-NONE` at an operand nothing decides, as for `if`).
- **The right side knows the left side**, as in `if a then b else False`: when `a` is a proposition (`n != 0`, `x < y`), `b` is checked knowing that `a` holds in `a && b`, and that it doesn't (`¬a`) in `a || b`, so an `auto` argument in `b` can use it. `i < xs.length && xs.getLt i == x` works (the `getLt` needs a proof of `i < xs.length`), as does `i >= xs.length || xs.getLt i == x`; in a chain `a && b && c`, `c` knows both `a` and `b`, and in `a || b || c`, `c` knows that neither holds. The fact needn't be the one asked for: any spelling it follows from by `auto`'s steps will do, so `xs.length <= i || …`, `xs.length < i + 1 || …` and `i + 2 <= xs.length && …` check that `getLt` too, in an `if`'s condition and an arm's guard as in a plain `Bool` (`examples/accept/or-right-side-knows-left-is-false.sw`); a left side it doesn't follow from is `E-AUTO-STUCK` at the right side (`examples/reject/or-right-side-needs-more-than-left.sw`). Two forms say nothing to the right side: a negated test, `!(i < xs.length) || …`, which is a `Bool` (write `i >= xs.length`), and the propositions of a named condition, `if h: i < xs.length && xs.getLt i == x`, where each side is a proposition on its own. Where the left side would have settled what the right side asks for, `E-AUTO-STUCK` says so and what to write: for a named condition, the condition without its name or two nested `if`s (`examples/reject/named-condition-right-side-needs-left.sw`, and `named-condition-or-right-side-needs-left.sw` for `||`); for a statement's `p ∧ q`, two hypotheses or `p → q` (`statement-and-right-side-needs-left.sw`); for the negated test, the opposite test (`negated-left-of-or.sw`). A `Bool` left side (`n == 0`, `xs.isEmpty`) says nothing about `b`, just as `if n == 0` doesn't: write `n != 0` or `n = 0` for the fact. When `b` needs no proof, `a && b` is the plain `if a then b else False` on the decision's `Bool`, so the library's lemmas about `&&` and `||` on `Bool`s apply to it; when it does, it's `if _: a then b else False` (`Decidable.elim`), as that `if` makes it.
- **An `if` on `a && b` knows both sides** (SW-1305): its `then` branch has the proof of `a ∧ b`, and `auto` uses each part of a conjunction in scope (and of a test fact, as what it reads as: [Readings](#readings-reading-and-read)), so `if i < xs.length && j < xs.length then xs.getLt i` and `if i < xs.length && 0 < i then xs.getLt i` work, as do a chain `a && b && c` and a guard `| (i, j) if i < xs.length && j < xs.length => xs.getLt i`. A `Bool` operand `c` is `c = True` there (`if wanted && i < xs.length then xs.getLt i`). When neither branch uses the proof, the `if` is the plain `if` on the `Bool` `a && b`, as before, and a proof follows it with one `match e: a && b with` (`examples/accept/match-if-and.sw`); this holds also when a branch calls a recursive function or has an inner `match`, whose helper is lifted after the `if` is written: the `if` is settled on `a && b` once the helpers are lifted and are seen not to take the proof. When a branch does use the proof, a proof matches on the parts instead (`match sum == target with`, then `match 2 <= count with`), and it's `if _: a ∧ b` decided by `Decidable.andThen`, which decides `b` only once `a` holds, as `&&` evaluates it. Where `b` itself used `a`'s fact (`i < xs.length && xs.getLt i == x`), the branch doesn't get the conjunction, whose right side would mention that proof. A conjunction given as a hypothesis (`h: b ≠ 0 ∧ c ≠ 0`) offers its parts to `auto` too, and a record of proofs (a `type … : Prop = { … }`) its fields, each taken apart again in turn (SW-5046, `examples/accept/record-of-proofs-facts.sw`).

Precedence, loosest first: `->`, then `<->`, then `\|\|`, then `&&`, then `=` `!=` `==` `<` `<=` `>` `>=` `in` `!in` `⊆` `⊇`, then `\|>` (the full table is under [Logic notation](#logic-notation-in--and-exists)). So `a \|\| b && c` is `a \|\| (b && c)`, `x < y && y < z` needs no brackets, and `p && q -> r` is `(p && q) -> r`. `not` is a function, so `not x < y` is `(not x) < y`: write `not (x < y)`; prefix `!` binds the same way, tighter than every binary operator (`!x < y` is `(!x) < y`). The printer shows `And p q`, `Or p q` and `Not p` as `p ∧ q`, `p ∨ q` and `¬p` (D1204). A single `&` is still an error.

A test (`test "…" := e`) takes `e` as a condition too: a `Bool`, or a proposition with a decision procedure, so `test "ordered" := 1 < 2 && 2 < 3` and `test "small" := 3 < 5` work. A test may also call code that fails or gives up (`{Fail}`, `{Abort}`), with nothing extra to write (D4044, D4045): `test "parses" := solvePart1 (parse example) == 290521`. If it fails, the test fails and shows the message, `✗ parses  ran  (failed: expected a digit, got 'x')`, kept with the cached result; giving up shows ``(failed: gave up (`Abort`))``. A test that comes out `False` without failing shows its comparison's sides as any test does, each computed on its own under `Std.Fail.testOutcome` (an `Ok` shown as its value, an `Err` as `failed: ` and the message); a test that failed shows only the message. A test that expects a failure compares `Fail.toResult (() => …) == Err "…"` (D4046). No other ability may go unhandled in a test (`E-ABILITY`): handle it there, as in `State.eval 0 (() => count xs) == 3`. Such a test is checked as `Std.Fail.testOutcome (() => e)`, a `Result Bool Text`; a test that performs nothing keeps its term and hash.

**Anywhere a `Bool` is expected**, a proposition with a decision procedure is decided, as Lean's `decide` coercion does: `List.filter xs (n => k * n <= size)`, `List.all xs (x => x < 10)`, `def le (a b: Nat): Bool := a <= b`. The expression is elaborated as usual; only if it turns out to be a proposition (its type is `Prop`) and the expected type is the library's `Bool` is it replaced by the test of its decision, `d.holds`, except that the standard decisions of `<=` and `<` on `Nat` and `Int` are read as the comparison itself: `a <= b` as a `Bool` is `Nat.leq a b` (`Int.leq`, `Int.less`; `a < b` on `Nat` is `Nat.leq (Succ a) b`), so it prints, computes and is generalised as that, and a `Bool` fact about it (`Bool.andLeft`, `match e: a <= b with`) is the `Nat.leq a b = True` you would write by hand. `==` and the other decisions stay the test of theirs, `d.holds` (`d.sound` and `d.complete` relate it to the proposition). A decision's test is its first field, so on `Nat` `a == b` computes to `Nat.equal a b`. A dependent `if` whose branches use the condition's proof, `if h: 3 < n then A n h = 1 else B n h = 1`, is decided by `Decidable.dite`, from the condition's decision and a decision of each branch under its proof: the search decides a premise `∀ (h: p) => Decidable (yes h)` with `h` bound, as a function of it (SW-6963, examples/accept/decide-dependent-if.sw). A proposition nothing decides is `E-AUTO-NONE` at the expression, saying a `Bool` is expected (`List.filter (g => g = f) gs` on functions). The same holds through a function's result: **where a function returning `Bool` is expected, a function returning a decidable proposition** is read as `x … => f x …`, with `f x …` decided as above, for any number of explicit parameters (D3816, as Lean's `Decidable.predToBool`). So with `let big := e => e.snd > 1` (a `Prop`, since nothing asked for a `Bool`), `entries.filter big` and `entries.count big` check, `xs.filter isSmall` for a `def isSmall (n: Nat): Prop := n < 3`, and `xs.sortWith later` for `later := (a b: Nat) => a ≥ b`; the term is the one `entries.filter (e => big e)` gives, which for a `Nat` or `Int` comparison is the comparison itself (`e => 2 <= e.snd`), so a lemma stated with the lambda written inline rewrites it. The name stays a proposition, so it also serves as a predicate (`List.memFilterIntro xs isSmall member (h: isSmall x)`). This is tried only where the function's type doesn't match otherwise, so it changes no program that checks without it; it doesn't reach a function whose result type is left to the use, as `xs.map big` (a `List Prop`). A function whose proposition nothing decides is `E-TYPE-MISMATCH`, "`Even` can't be used as a `Bool` test", with a note to write the test as a function returning `Bool` (examples/accept/prop-function-as-bool-test.sw, reject/prop-function-not-decidable.sw). A function whose proposition is a `match` on its arguments, as `let less := match | (a, b) => a < b` in `pairs.find less`, is decided arm by arm: the decision is a `match` of the same shape whose arms are the arms' decisions, checked by the kernel like any definition. Each arm must be decidable, and the error names an arm that isn't (SW-6921; examples/accept/let-match-decided-arm-by-arm.sw, reject/let-clause-lambda-bool-test.sw). This covers a `match` written in the definition that uses it as a test, on a type without indices, with nested and number patterns and a `match` inside an arm; an arm with a guard (an `if` in the pattern) isn't decided yet, nor is a top-level definition by clauses returning a `Prop`. Where a proposition is expected nothing changes, and conditions (`if c`, `&&`, `||`, `not`, `test`) still try the `Bool` reading first and then the proposition, as above.

**A comparison as a side of `=` or `!=`** is a proposition, so `(a < b) = (c < d)` is an equation between propositions. When that fails because the other side is a `Bool` (`(List.foldLeft xs 0 Nat.max < k) = (0 < k && List.all xs (x => x < k))`, whose right side is a `Bool` `&&`), the equation is read again, with everything the first reading did undone, with each comparison side as the `Bool` it decides, as if written `((… < k): Bool)`; if that fails too, the first reading's error is reported (SW-944). A goal printed with such an equation pastes back as the same term. Example: `examples/accept/comparison-beside-bool.sw`.

### A `Bool` as a proposition

A `Bool` expression `b` where a proposition is expected is the proposition `b = True` (D3482, docs/proposals/bool-as-proposition.md §4): the same term as writing `= True` out, so the two spellings hash the same. It applies in a theorem's statement, a binder's type (`(h: isSmall n)`), `∀` and `∃` bodies, a type ascription, `if h: b` and `let h: b := …`, each operand of `∧`, `∨`, `¬`, `→` and `↔` there, and an argument whose type is `Prop` (the body of `n => isSmall n` given for `Nat → Prop`). The coercion is of the whole expression: `(h: if c then a else b)` is `(if c then a else b) = True`, not an `if` between two propositions; only `&&`, `||` and `not` are taken apart first, as the connectives.

It doesn't apply where a type of data is expected (`List b` is `E-TYPE-MISMATCH`), where the expected type isn't known yet, or to a side of `=`: in `p = (a ∧ b)` with `p: Prop`, the `∧` side isn't read as a proposition, and its `Bool`s are `E-NOT-A-TYPE`, whose note says to write `= True` out. That keeps a comparison of `Bool`s from turning into an equation between propositions (`examples/reject/bool-side-of-equation.sw`).

Goals, hovers and errors print `b = True` as `b` (`h: isSmall n`, `h: ¬a`, `h: a ∧ b`), except where that text would read back as another proposition: a test whose top is `&&` or `||` keeps it (`(a && b) = True`), as do `a != b` (which would read back as `a ≠ b`), a side of `=` (`(a = True) = (b = True)`) and the constants (`False = True`). `Bool.not a = True` prints as `a.not`, never `!a`. `b = False` prints as written. The split equations `cases` reports keep `= True` too (`the case a = True, b = False`). `stitchwort doc` shows a header as it is written.

### Readings: `@[reading]` and `.read`

A fact about a test, `e = True` or `e = False` with `e: Bool`, is used as the proposition the test stands for through a **reading** (docs/proposals/bool-as-proposition.md §5, §6): a theorem marked `@[reading]` whose statement is `f x… ↔ P` (for `= True`; a `Bool` there is read as `= True` as usual) or `f x… = False ↔ P`, with the test `f` applied to the theorem's parameters, each exactly once.

```
type Within (lo x hi: Nat): Prop = { low: lo ≤ x, high: x ≤ hi }

def within (lo x hi: Nat): Bool := lo <= x && x <= hi

@[reading]
theorem withinReads ∀ (lo x hi: Nat): within lo x hi ↔ Within lo x hi := …

theorem high ∀ (lo x hi: Nat) (h: within lo x hi): x ≤ hi :=
  match h with
    | { low, high } => high

theorem low ∀ (lo x hi: Nat) (h: within lo x hi): lo ≤ x := h.read.low

theorem self ∀ (x: Nat): within x x x := { low = Nat.leRefl x, high = Nat.leRefl x }
```

- **Patterns.** A constructor or record pattern on a test fact matches the reading's `P`: `| { low, high }` above, `| Both ha hb` on `(a && b) = True`, `| Inl na` on `(a && b) = False`. Each pattern reads one layer: under it, a name binds the next test fact as it is (`Both _ rest` gives `rest: (b || c) = True`), and a nested pattern reads that in turn. In a `let` pattern too (`let Both ha _ := h`). A tuple pattern does the same, so a whole chain of `&&` is taken apart at once: `let (a, b, c, d, e) := h.read` on a five-part `&&` fact gives `a` as the first part and `b` to `e` as the later parts' test facts, each used as its proposition with `.read`; without `.read`, `let (a, b, c) := h` reads the fact itself (`examples/accept/proof-tuple-test-chain.sw`).
- **Building.** Where a test fact is expected, a constructor of a proposition (`Both ha hb`, `Inr hb`) or a record literal builds the reading's `P` and the fact from it A tuple builds a reading that is `∧` or `∃`, nested as it takes one apart: `(ha, hb, hc)` proves `(a && b && c) = True`, the term `Both ha (Both hb hc)` gives (SW-5214; `examples/accept/proof-tuple-build-test-fact.sw`). A reading that isn't one, as `||`'s `∨`, is `E-NO-READING` ("built with a tuple"), and too many parts `E-TUPLE-PARTS`.
- **Building from a proof** (D3549a, docs/proposals/bool-as-proposition-building.md). Where a test fact is expected, a proof of its reading is accepted too, and the fact built from it: `m: x ∈ xs` where `xs.contains x` is expected, `less: n < m` for `(m <= n) = False`, `same: a = b` for `(a == b) = True` at `Nat`. The readings are tried a layer at a time while each is a test fact again (`((a != b): Bool) = True` reads as `(a == b) = False`, then `a ≠ b`), and for `e = False`, last, the plain `¬(e = True)`. A lambda is checked against the first that is a function type, so `isZero => arithmetic` builds `Nat.equal n 0 = False` with `isZero: n = 0`. It happens only where the term doesn't fit the fact as it is, so a fact used as an equation (`same.flipped`, a `rewrite` rule) and a term with no expected test fact (an untyped `let`) are unchanged; never from a bare `byComputing`, which is checked as the equation itself (`(byComputing: b = b)`, given its type, is a proof of `b = b` like any other), or from a written `.read` (read and then built would turn one test into another, silently); and never a whole compound: a proof of `x ∈ xs ∧ x < 3` doesn't build `(xs.contains x && x < 3) = True`, `Both` does, part by part. The compiler tries it after a declaration has failed with such a mismatch and checks the declaration again with the fact built there (every `match` arm that failed so at once), so a program that checks without it is never changed by it; at most 8 places in one declaration. Hover on the term says what it built. `STITCHWORT_BUILD=0` turns it off, for comparison (`examples/accept/build-from-reading.sw`, `examples/accept/build-keeps-meaning.sw`, `examples/reject/build-*.sw`).
- **`.read`.** To use the whole fact as its proposition, write `.read`: `h.read` is the fact as `P` (the guide's [Tests and propositions](guide/10-proofs.md#tests-and-propositions) teaches this in order), and a field of `P` can be taken straight from the fact: `h.left` is `h.read.left`. A fact `e = False` whose test has no reading of its own reads as `¬e`.
- **Which reading.** By the test's head as written: a function's own reading, else the reading of what its definition unfolds to, one definition at a time (up to 8; an `opaque` definition isn't unfolded). Before that, a **decision's test** whose decision doesn't compute, `d.holds` for a `d: Decidable p` that is a variable or a call stuck on one (a hypothesis, or `x == y` on a type known only to have `DecEq`, whose `==` is `(DecEq.decide x y).holds`), reads as `p`, and its `= False` as `¬p`, with no `@[reading]`: the proofs are the decision's own, `d.sound h` and `d.complete q` for `= True`, `Decidable.refute d h` and `Decidable.toBoolOfNot d n` for `= False` (`examples/accept/readings-decisions.sw`). A decision that computes is read by its test: `(List.decMem x xs).holds` is `xs.contains x`, read as `x ∈ xs`. A type with a derived `DecEq` (sum type, record, or a container's member) gives its test `T.%same`, which `==` computes to, the readings `T.%sameReads` (`c = d`) and `T.%sameReadsFalse` (`c ≠ d`), made from `T.%sameSound` and `T.%sameComplete` and filed with the instance (a derived decision of a record of propositions likewise: `T.%holds`, read by `T.%holdsReads` as the record and by `T.%holdsReadsFalse` as its negation), so `(c == d) = True` reads as `c = d` for a record too, not as the conjunction of its fields (`examples/accept/readings-derived-eq.sw`). The core gives `&&`, `||` and `not` theirs: `(a && b) = True` is `a ∧ b`, `= False` is `a = False ∨ b = False`; `(a || b) = True` is `a ∨ b`, `= False` is `a = False ∧ b = False`; `not a = True` is `a = False`, `= False` is `a = True`. Std gives `xs.contains x` (`x ∈ xs`; `= True` only), `Nat.equal m n` (what `m == n` is on `Nat`: `m = n`, and `m ≠ n` for `= False`), `Option.isSome o` (`∃ x, o = Some x`; `= False` is `o = None`), `Option.isNone o` (`o = None`; `= False` is `∃ x, o = Some x`), `List.isEmpty xs` (`xs = []`), `Text.isEmpty t` (`t.toList = []`), `Set.isSubset a b` (`∀ k, k ∈ a → k ∈ b`), `set.contains x` (`x ∈ set.toList`; `= False` is `x ∉ set.toList`, since `x ∈ set` is the test itself) and `Map.contains m k` (`k ∈ m.keys`, likewise; `Set.memToListFromList` takes `x ∈ (Set.fromList xs).toList` to `x ∈ xs`; `examples/accept/readings-set-contains.sw`), and `List.noRepeats`, `List.isSortedBy` and the like theirs; `Set.isEmpty` and `Map.isEmpty` read as what they unfold to. `xs.any p` reads as `∃ x, x ∈ xs ∧ p x` (`= False`: `∀ x, x ∈ xs → p x = False`) and `xs.all p` as `∀ x, x ∈ xs → p x` (`= False`: `∃ x, x ∈ xs ∧ p x = False`), and `Array`'s, `NonEmptyList`'s and `Text`'s `any` and `all` read as what they unfold to (`examples/accept/readings-any-all.sw`). Where nothing reads, `E-NO-READING` says what the test is and, for a pattern, what it reads as instead. Where a test fact is given for what it reads as (`found: xs.contains x` where `x ∈ xs` is wanted), the `E-TYPE-MISMATCH` has a note saying what it reads as and to add `.read` (`examples/reject/reading-needs-read.sw`).
- **In `auto` and `cases`.** A test fact in scope is used as what it reads as, taken apart in turn (docs/proposals/bool-as-proposition.md §9): `auto` and `cases`'s hypothesis closer see the sides of a conjunction and what a test fact reads as, so `h: (xs.contains x && ys.contains x) = True` gives `x ∈ xs` and `x ∈ ys`, `h: (p == q || p.x == 0) = False` gives `p ≠ q`, and `h: o.isSome = False` gives `o = None`. `auto` also applies a `∀` in scope once, to a member it can see: with `h: xs.all (x => x < 5) = True` (which reads as `∀ (x: Nat) => x ∈ xs → x < 5`) and `m: y ∈ xs`, it proves `y < 5`, and with `h: ∀ (x: Nat) => x ∈ xs → x ≠ 0` it proves `y ≠ 0`. Its binders are taken off only as far as the rest matches the goal, so a conclusion that is a negation or a function type stays whole. Each premise left after matching the conclusion must be a hypothesis or a part of one, nothing deeper. A rule's conclusion isn't read: `xs.all (x => x != 0) = True` reads as `∀ (x: Nat) => x ∈ xs → (x != 0) = True`, whose conclusion `(y != 0) = True` doesn't match a goal `y ≠ 0`; write the `∀` with `≠`, or use `.read` on the instance. A context reads at most 64 test facts for this, the latest first. Goals aren't read: a goal is decided from its proposition, as before (`examples/accept/auto-readings.sw`, `examples/accept/cases-readings.sw`, `examples/reject/auto-readings-no-member.sw`).
- **Declaring one.** The test is the function applied to the theorem's parameters, each once, except that a function over an effect row `{e}` (`List.any: (xs: List a) → (p: a → {e} Bool) → {e} Bool`) is stated with pure arguments, `(p: a → Bool)`, which fixes its row to the empty one: a test fact's test is a `Bool`, which `{e} Bool` is only at the empty row. Such a reading fits only tests at the empty row; a test whose row may perform (a function with a `Bool` result that never calls its callback) doesn't fit, and `E-NO-READING` says so (`examples/reject/reading-impure-row.sw`). `E-READING-SHAPE` if the statement isn't an `↔` of that form, or its test passes the function more arguments than the function takes (`def tiny: Nat → Bool := small` takes none, so `tiny n` unfolds to `small n` before anything reads it: declare the reading on `small`, or write `def tiny (n: Nat): Bool := small n`), `E-READING-OVERLAP` for a second reading of the same test and polarity, and `E-READING-PLACE` unless the reading is declared where its test's function is (its namespace in a project, its file in the library), so a reading is in scope whenever its test is. Which declarations see a reading is decided by what depends on what, not by where they're written (D3537): every declaration that mentions a test function with a reading is checked after the reading, wherever it is in the file or namespace, except the reading's own dependencies (a lemma its proof uses), which read the test as what it unfolds to, as the reading's proof does; an error there says the reading isn't available because it depends on that declaration. A reading's own proof can't use it; one whose proof has an error is still filed, as its stand-in, so what reads through it relies on it, as any use of a theorem with an error does. The reading found doesn't depend on whether calls are kept folded while checking (`STITCHWORT_GLUE=0`): the test is taken from the fact's type as written. **A decision of what a test reads as** should test with that test, so `if Small n` and `if isSmall n` are one computation, which `rewrite` and `match h:` treat alike: an `instance` of `Decidable P` whose `holds`, through the decisions it is made from, isn't a call of the function a positive reading of `P` is stated for gets the warning `W-DECISION-TEST` (docs/proposals/bool-as-proposition.md §13), at whichever of the two is checked second (`examples/accept/reading-decision-test.sw`). The check covers an equation `a = b` at a data type too: a decision of `a = b` whose `holds` isn't the function a positive reading says reads `a = b` gets the warning (`examples/accept/reading-decision-test-equality.sw`). Only the function is compared, not its arguments, which come from the decisions it is made from. Only a reading whose `P` is its head applied to the reading's own parameters, each once (`Small n`, `List.Mem x xs`), is paired: a connective or relation that std decides generically (`lo ≤ x ∧ x ≤ hi`, `n ≤ 10`) isn't, and neither is an instance that takes a decision (`Decidable.and`), whose test is built from the decisions it is given. A generated instance (a proposition record's derived decision) isn't warned about either. Both sides look only at what the module can see (its own declarations, the namespaces it depends on, the library files it needs), so the warning doesn't depend on what else a run loaded. Examples: `examples/accept/bool-readings.sw`, `examples/reject/reading-*.sw`, `examples/projects/accept/readings-across-namespaces`.

### Chained comparisons

`a <= b < c` is `a <= b && b < c`, as in mathematics (SW-1339, D2385-D2391). `<` and `<=` chain together, as do `>` and `>=`, for any number of links: `0 <= i < n`, `hi >= x > lo`, `a < b <= c < d`. Each link is the comparison it would be alone (`>` and `>=` are flipped as a single one is, the links keeping the order written), joined as `&&` joins them, grouping to the right. A chain is one operand of a longer `&&`: `lo <= x <= hi && p` is `(lo <= x && x <= hi) && p`, so `h.left` is the whole range and `h.left.left` its lower bound. It sits where a comparison does, so arithmetic and `|>` in an operand bind tighter, and it works wherever `&&` does: as a `Bool`, in an `if` or a guard (whose branch knows `lo ≤ x ∧ x ≤ hi`, so `auto` and `arithmetic` use each part), after `if h:`, in a theorem statement or a hypothesis, and in a `test` (a failure shows the link that was false).

**The middle is computed once.** A middle operand that is a name or a literal is written twice, so the chain is the very term of the conjunction written out, with the same hash. Any other middle (`1 <= digits.length <= 3`, `0 < Parse.nat() <= 9`) is bound once, as `let x := middle; lo <= x && x <= hi` with a hidden name, and the operands run in the order written: if the first operand is also not a name or a literal it is bound first, and an operand after a link is only run if the links before it hold (`a < f x < g y < b` runs `g y` only if `a < f x`). Where a proposition is wanted (a statement, a hypothesis, the fact an `if` or a guard learns) the middle is put back in place of the hidden name, so goals read `lo ≤ f x ∧ f x ≤ hi` and never show the binding; a guard's equations, which state a guard written as a `Bool` as that `Bool` (D3699), have the middle put back in the `Bool`, `(lo <= f x && f x <= hi) = True`; the `Bool` that runs, and the decision of an `if` or `if h:` on the chain, keep the binding, so the middle is computed once. (A chain inside a larger proposition of an `if h:`, as in `if h: p && lo <= f x <= hi`, is decided as the written-out conjunction and computes `f x` twice.)

**What doesn't chain** (also when the chain would start with it, `a = b < c`) is `E-COMPARISON-CHAIN`, with a message that says what to write: `<`/`<=` mixed with `>`/`>=` (`a < b > c`, which says nothing about `a` and `c`), `=` and `==` (for now), `!=` (`a != b != c` doesn't mean all three differ) and `in` (also a `⊆` or another comparison after a membership test, `x ∈ xs ⊆ ys`). Write the comparisons separately, joined with `&&`. `calc` is unchanged: its steps are one relation each, and it has its own chains. A section takes one operator: `(<= 3 <= 4)` is a syntax error, write a lambda.

Examples: `examples/accept/chained-comparisons.sw`, `examples/reject/chained-comparison-*.sw`.

### Ranges

`a ..< b` is the numbers from `a` up to, not including, `b`; `a ..= b` is the numbers from `a` through `b`. Each is a call of `List.range`, so a range is an ordinary `List Nat`: `0 ..< 3` is `[0, 1, 2]`, `1 ..= 3` is `[1, 2, 3]`, `4 ..= 4` is `[4]`, and `5 ..< 2` is `[]` (an end below the start gives nothing). In a proof, `arithmetic` and `auto` read a hypothesis `x ∈ a ..< b` (or `..=`) as `a ≤ x` and `x < b`, and prove such a goal from the two bounds (`List.memRangeBounds`, `List.memRangeOf`; also when the start is a number and the range has computed to `List.rangeFrom`). Where a `Bool` is expected, `x in a ..< b` is `List.inRange x a b`, two comparisons instead of a walk of the list; `List.inRangeIff` and `List.containsRange` relate it to the proposition and to `contains`. `a ..< b` is `List.range a b` and `a ..= b` is `List.range a (b + 1)`, so `a ..= b` and `a ..< b + 1` are the same term (`byComputing`). On `Int` ends a range is `Int.range a b` (and `Int.range a (b + 1)` for `a ..= b`), a `List Int`, chosen by the ends' type as `+` and `<` are: `-2 ..< 2` is `[-2, -1, 0, 1]`, and a start past the end gives `[]`. It gets the same as the `Nat` range: goals print it back as `a ..< b` or `a ..= b`; `arithmetic` and `auto` read `x ∈ a ..< b` as its bounds and prove it from them (`Int.memRangeBounds`, `Int.memRangeOf`, also on `Int.rangeFrom`, what it unfolds to); a `Bool` `x in a ..< b` is `Int.inRange x a b`; and `Int.memRange`, `Int.lengthRange` (length `(b - a).toNat`) and `Int.inRangeIff` are its facts (`std/Int/Range.sw`, `std/Int/RangeLemmas.sw`). An end that is an `Int`, or a negative numeral, makes the range an `Int` one, so the other end must be an `Int` too: a `Nat` end is `E-TYPE-MISMATCH`, with a note to convert it with `.toInt` (`examples/accept/int-range.sw`, `examples/reject/int-range-mixed.sw`). When both ends are non-negative numerals the range takes its element type from what's expected: `Int` when the other side of `∈` or `in` is an `Int` (`x in 0 ..< 3` with `x: Int`) or a `List Int` is expected (`def xs: List Int := 0 ..< 3`), `Nat` otherwise (SW-5407, `examples/accept/int-range-numerals.sw`; a `for` generator's source has nothing expected, so `[for i in 0 ..< 3 => …]` stays `Nat`). Other types (`Text`, `Char` and the rest) don't range yet: `"a" ..< "z"` is `E-TYPE-MISMATCH` with a note saying so (docs/proposals/ranges.md). A `new` type over `Nat` (`type Minute = new Nat`) ranges too, both ends being that type (D3833): `a ..< b` is `(a.value ..< b.value).map Minute`, a `List Minute`, and `a ..= b` likewise, so std's lemmas about `Nat` ranges apply through `.value`. A bare number as an end is the new type's usual literal error ("write `Minute 5`"), unless the type was declared `with literals`; a `Minute` with a `Nat` or a `Second` is `E-TYPE-MISMATCH` (`examples/accept/new-type-range.sw`, `examples/reject/new-type-range-mixed.sw`, `-two-types.sw`).

A range binds more loosely than `++` and arithmetic, and tighter than the comparisons, `in` and `|>`, and is not associative:

| Written | Means |
|---|---|
| `a ..< b + 1` | `a ..< (b + 1)` |
| `0 ..< xs.length` | `0 ..< (xs.length)` |
| `0 ..< n \|> .map f` | `(0 ..< n) \|> .map f` |
| `x in 0 ..< n` | `x in (0 ..< n)` |
| `0 ..< 3 == [0, 1, 2]` | `(0 ..< 3) == [0, 1, 2]` |
| `a ..< b ..< c` | `E-PARSE` |

A dot binds tighter than a range, so a method on a range needs brackets, `(0 ..< n).length`; the pipe reads better, `0 ..< n |> .map f`. In a spread a range needs no brackets: `[0, ..2 ..< n]`. Ranges are written with spaces (the formatter puts them in); a bare `a .. b` or `a..b` is `E-PARSE`, whose message names the two forms and, inside brackets (`[2..n]`), says that the spread is `[2, ..n]` and that a range needs no brackets.

`W-RANGE-IN-BRACKETS` is a warning for a list literal whose only item is a range, `[0 ..< n]`: that is a list of one list. Write `0 ..< n`; `[(0 ..< n)]` says the nesting is meant.

The lint `range` suggests the range for a written `List.range a b` and `List.range a (b + 1)`, with a same-term fix (docs/syntax.md, "Lints").

Goals, hovers and messages print `List.range a b` as `a ..< b`, and `List.range a (b + 1)` as `a ..= b`; they are the same term, so `0 ..< n + 1` written by hand prints as `0 ..= n`. A goal where the range has been taken apart by computation (a numeral start, `2 ..< n + 3`) shows what it computes to (`List.rangeFrom`), as any call does. The facts proofs use are `List.memRange` (`x ∈ a ..< b ↔ a ≤ x < b`), `List.lengthRange` and `List.rangeAppend`.

A step has no syntax: `List.stepRange from until step` is the numbers `from, from + step, …` below `until` (`List.stepRange 1 10 3` is `[1, 4, 7]`; step 0 gives just `[from]`), and `xs.everyNth step (from := r)` is every `step`-th element from index `r`, Python's `xs[r::step]` (`Text.everyNth` likewise; step 0 gives just the element at `r`). Facts: `List.memStepRange` (`x ∈ List.stepRange a b p ↔ a ≤ x < b ∧ (x - a) % p = 0`, for every `p`), `List.lengthStepRange`, `List.stepRangeOne`, `List.getStepRange`, `List.everyNthIndex` and `List.everyNthRange`. `arithmetic` and `auto` read a hypothesis `x ∈ List.stepRange a b p` as `a ≤ x` and `x < b` (`List.memStepRangeBounds`; not the step's own condition, which is `List.memStepRange`, and a goal `x ∈ List.stepRange …` isn't proved from bounds; `examples/accept/stepped-range-omega.sw`). `Array.everyNth` (`std/Array/Stride.sw`) is the array's: `array.everyNth step (from := r)` reads the indexes `List.stepRange r array.size step` straight from the buffer, O(the number kept), and `Array.everyNthToList` says it is `array.toList.everyNth step (from := r)`. docs/proposals/stepped-ranges.md.

Examples: `examples/accept/ranges.sw`, `examples/accept/ranges-omega.sw`, `examples/accept/ranges-pipes.sw`, `examples/accept/range-in-brackets.sw`, `examples/reject/range-*.sw`.

### List comprehensions

`[for p in xs, q in ys, let r := e, if c => result]` is a list built from others (docs/proposals/comprehensions.md, D3793-D3796): for each element of `xs` matched against `p`, then each of `ys` matched against `q`, and so on (the first generator slowest), the `result` for every combination that the guards keep, in order. Between `[for` and `=>` come qualifiers separated by commas, and the first is a generator:

| Qualifier | Meaning |
|---|---|
| `p in xs` | each element of the list `xs` (a `List` or a `NonEmptyList`), matched against the pattern `p` (any pattern a lambda takes) |
| `some p in xs` | the same, keeping only the elements `p` matches |
| `if c` (or `if h: c`) | keep this combination only if `c` |
| `let p := e` | a name for the later qualifiers and the result |

Each qualifier sees the names bound before it, the result sees them all, and none is seen outside the brackets. A later source may use earlier names (`b in a ..= n`) and is computed once per outer element. A source is read up to the next `,` or the `=>`, as a guard is, so `x in xs => e` doesn't read `xs => e` as a lambda; a range needs no brackets (`x in 0 ..< n`). `some in xs` binds a name `some`; before a pattern, `some` is the mark. A comprehension that starts with `if` or `let` after its `for`, or has no `=>` and result, is `E-PARSE`; an item `if c => x` without `for` is a guarded item ("List items" above), among other items or alone. Inside the brackets lines continue as in any list literal.

A comprehension may also be one item among others: `[a, for x in xs => f x, b]` joins its results in at that place, and is the same term, with the same hash, as the spread written by hand, `[a, ..[for x in xs => f x], b]` (docs/proposals/collection-literals.md §5.4, stage 3; `examples/accept/list-for-item.sw`). Its qualifiers are the ones above, it may come anywhere and any number of times beside elements, spreads and guarded items, and it ends at the `,` after its result, so in `[for x in xs => x, y]` `y` is one more item, there once. Alone in its brackets, with a trailing comma or not, it is the comprehension as before, with the same term. Its result is an element or a spread: a guarded item there, `[for x in xs => if c => x]`, is `E-PARSE` with a note to put the condition among the qualifiers. Where a `NonEmptyList` is expected it counts as a spread, as a guarded item does. The formatter prints it as written, on one line, and a list with one that breaks has one item a line; `tools/fmt` refuses a file with one, as it refuses guarded items (D3959).

A source is a `List`, or any container whose type has a `ToList` instance, as for a spread ("List spreads"): a `NonEmptyList` (such as a group from `groupBy`), an `Option`, a `Set`, a `Map` (its pairs, `(key, value) in m`), an `Array`, a `Vec`, a `Bag`, or a type of your own with an instance. Such a source is read through its type's `toList`, so `x in group` is the same term, with the same hash, as `x in group.toList`, and the comprehension is still a `List` (`examples/accept/comprehension-nonempty.sw`, `examples/accept/list-spread-to-list.sw`). Which it is comes from the source's type where the comprehension is checked, a type defined as one of these seen through; a source whose type isn't known yet there is taken to be a `List`. Any other type is `E-TYPE-MISMATCH` ("a comprehension reads from a list"), with notes saying what a source may be and how to declare an instance; a `Text` has none on purpose, and its note says to write `t.chars` (`examples/reject/comprehension-source-no-to-list.sw`).

It is the calls of the library's `List.map`, `List.filterMap` and `List.flatMap`, by their full names (a program's own functions of those names aren't used), and nothing else reaches the kernel:

| Shape | Becomes |
|---|---|
| last generator, nothing after it | `xs.map (p => result)` |
| last generator with guards | `xs.filterMap (p => if c then Some result else None)` |
| last generator marked `some` | `xs.filterMap (match some \| p if c => result)`, a guard straight after it the alternative's |
| an earlier generator | `xs.flatMap (p => rest)`, with guards `xs.flatMap (p => if c then rest else [])` |
| an earlier generator marked `some` | `xs.flatMap (match \| p if c => rest \| _ => [])` |
| `let p := e` | `let p := e` around what follows |
| a spread result, `=> ..e` | the last generator as an earlier one, with `e` for `rest`: `xs.flatMap (p => e)`, with guards `if c then e else []`, marked `some` `match \| p if c => e \| _ => []` |

A spread as the result, `[for row in rows => ..row.cells]`, joins each result's elements in, as `..` does in a list literal (§4.7): `[for a in xs, b in ys => ..[a, b]]` gives two elements for each pair, and a combination a guard or `some` drops gives `[]` (`examples/accept/comprehension-spread.sw`). The spread is the whole result: `=> ..e, x` is `E-PARSE` (spread a list of them, `=> ..[..e, x]`), and `=> [..e, x]` is a list of lists, one per combination.

So `[for row in 0 ..< h, column in 0 ..< w => (row, column)]` is the same term as `(0 ..< h).flatMap (row => (0 ..< w).map (column => (row, column)))`, with the same hash (`examples/accept/comprehension.sw`), and goals, hovers and messages show the calls (D3796). Abilities in a source, guard or result are the calls' own: they run in loop order, for each element its guards, then what is inside it (`examples/accept/comprehension-abilities.sw`).

A generator's pattern must match every element, as a lambda's must: `[for Some x in items => x]` is `E-FOR-REFUTABLE`, whose fix writes `some Some x` (D3795). `some` on a pattern that matches every element, with no guard straight after it, warns `W-MATCH-TOTAL` ("leave out `some`"), whose fix deletes it. A comprehension is always a `List`; for a set or a map, follow it with `.toSet` or `.toMap`. A record result needs no type note where the comprehension's own type is known. The formatter prints one on a line if it fits; otherwise `[ for ` and the first qualifier, each other qualifier on its own line under the first, the last ending in `=>`, and the result below at 2 with the `]` after it.

The lint `comprehension` (a hint, `stitchwort lint --fix=comprehension`) finds the `flatMap` nests that write one and rewrites them to the same term, keeping each piece as written; where two or more `flatMap`s end in a body that is no further `map`, `flatMap` or `filterMap` over a lambda, that body is a spread result, `xs.flatMap (a => ys.flatMap (b => f a b))` becoming `[for a in xs, b in ys => ..f a b]` (`examples/accept/lint-comprehension.sw`; see [Lints](#lints)).

Examples: `examples/accept/comprehension*.sw`, `examples/reject/comprehension-*.sw`.

### `let p <- e`: steps through `Option` and `Result`

A block line `let p <- e` (or `let p ← e`) takes the value out of the `Option` or `Result` `e`, or of a value of another type with a `Monad` instance (below), for the rest of the block (D3823, [proposals/direct-style-option.md](proposals/direct-style-option.md)). If `e` is `None`, the block is `None`; if it is an `Err`, the block is that `Err`. There is no `do` and no wrapping: the block gives an `Option` (or `Result`) itself, so its last line is one, written out, `Some (…)`, `Ok (…)` or another call that gives one.

```
def Gate.fire (gate: Gate) (wires: Wires): Option Nat :=
  let left <- wires.get gate.left
  let right <- wires.get gate.right
  Some (left + right)
```

- **Meaning.** `let p <- e` followed by the lines `rest` is `e.flatMap (p => rest)`, by the library's own `Std.Option.flatMap` or `Std.Result.flatMap` (a program's own `Option.flatMap` is never called). When `rest` is a single line `Some r` (or `Ok r`), it is `e.map (p => r)`. So `Gate.fire` is the same term as `(wires.get gate.left).flatMap (left => (wires.get gate.right).map (right => left + right))`, with the same hash, and goals, hovers (on the `<-`) and messages show the calls; a proof goes through it with `Option.flatMapEqSome`, `Option.mapEqSome`, `Result.flatMapEqOk` or `cases` (`examples/accept/let-arrow.sw`).
- **Which type.** Chosen by the type of `e`, as a dot call's namespace is (a type defined as `Option …` is seen through, and a type not known yet waits, as `.field` does). `Option` and `Result` as above; any other type with a `Monad` instance as below. A `List` is one of these (D4029, SW-6446): its instance's `flatMap` is `List.flatMap`, so `let x <- xs` followed by `rest` is `List.flatMap xs (x => rest)`, once for each element, the results joined, and the last line is a list (`[r]`, `if c then [r] else []`, or any other); the rest may perform what the block may (`examples/accept/let-arrow-list.sw`). The hint `arrow-list` points such a block to the [comprehension](#list-comprehensions) that says it directly: `let x <- xs; let y <- ys; if c then [r] else []` is `[for x in xs, y in ys, if c => r]`. A type with no instance is `E-BIND-TYPE` too, with a note saying to give it one (`examples/reject/let-arrow-no-monad.sw`). A `Result`'s steps share one error type; an `Option` in a block that gives a `Result` is converted first, `let x <- o.toResult "why"`.
- **A program's own monad** (docs/proposals/lawful-monad.md §4.4, SW-6436). On a value of a type with a `Monad` instance ([interfaces over a type constructor](#interfaces)), `let p <- e` calls the definition the instance's `flatMap` field is, by name, written as a library function would be: with `instance Logged.instMonad: Monad Logged := { flatMap = Logged.flatMap, … }` (or `Monad.fromFlatMap Logged.pure Logged.flatMap …`), the block is `Logged.flatMap e (p => rest)`, and goals show that call. The rest is checked against `Logged.flatMap`'s own type, so if its callback may perform an ability (`(k: a → {e} Logged b): {e} Logged b`), the rest may perform what the block may, as on `Option` (`examples/accept/let-arrow-monad.sw`; a thunk, `examples/accept/let-arrow-thunk.sw`). Where the instance's field is a lambda, or the value's type is a type variable read through a `Monad` dictionary in scope (`[auto monad: Monad f]`), the block is `Monad.flatMap e (p => rest)` and the rest is checked against the interface's field, a pure function: a pure block reads as before (`examples/accept/let-arrow-monad-lambda.sw`), and one that performs an ability is `E-ABILITY`, with a note saying to write the field as a named function (`examples/reject/let-arrow-monad-lambda-effect.sw`). The last line is a value of the same type, written out (`Monad.pure r`, or the type's own); a last line `Some r` or `Ok r` is `E-BIND-END` there.
- **The pattern** is any a `let` takes, `let (guard, naps) <- …` or a record, and must match every value: `let Some x <- o` is `E-LET-REFUTABLE` (`<-` has already taken the `Some` off). There is no type annotation; annotate `e` instead, `let x <- (e: Option Nat)`.
- **Where.** Any block: a definition's body, a `match` arm, a lambda's body, the value of another `let` (`examples/accept/let-arrow.sw`). What a `None` skips is always the rest of *that* block, so `xs.map (x => let y <- f x; …)` gives a list of `Option`s, one per element. A comprehension's `let` is `:=` only (`E-PARSE`).
- **Abilities.** `flatMap` and `map` take a function in any row, so the rest of the block may perform what the block may: in a `{Fail} Option Nat` function, `let guard <- theOnly guards "guards tie"` then lines that fail on a tie, where `theOnly: {Fail} Option a` gives `None` for no value; a missing value stays `None`, a failure is the ability's (`examples/accept/let-arrow-effectful.sw`). To fail on a `None` instead, use `.orFail` or `.orAbort`.
- **Errors.** The last line not an `Option`: the usual `E-TYPE-MISMATCH`, with a note to write `Some (…)` (`examples/reject/let-arrow-unwrapped.sw`). The last line written `Some …` in a block that reads a `Result` (or `Ok …` for an `Option`): `E-BIND-END` (`examples/reject/let-arrow-other-wrapper.sw`). Examples: `examples/reject/let-arrow-*.sw`.
- **Formatting.** The Rust formatter prints `let p <- e` as written, keeping `<-` or `←` (D1209). The self-hosted formatter (`tools/fmt`) refuses a file with one, as it refuses any construct outside its slices (D3688).

`<-` is two tokens, `<` and `-` with nothing between them, so `a<-1` is still `a < -1`; `←` is the same arrow, here and in `rewrite ← h`.

### `if` lines: a step, or a check that leaves the block

A line of a block may be an `if` with no `else`, as long as more lines of the block follow it (D4061, [proposals/early-exit.md](proposals/early-exit.md)). It reads as in most languages: if the condition holds, do the branch; then carry on with the lines below.

```
def Row.at (row: Row) (column: Nat): {Fail, IO} Tile :=
  if column >= row.tiles.length then Fail.fail "column ${column} is off the row"
  if column == 0 then IO.print "at the edge"
  row.tiles.getLt column
```

- **Two readings, chosen by the branch's type.** A branch that can't return (it fits `Empty`, the type with no values, with the block's abilities: `Fail.fail`, `Abort.abort`, `Fail.stop`, `Each.each []`, `Void.absurd h`, a helper of any result type such as `def giveUp (msg: Text): {Fail} a`, a block or `if` that ends in one) makes the line a **check**: it is `if c then e else <the lines below>`, the nested form, the same term with the same hash, so the lines below know what an `else` knows (`¬P` for a decided proposition, `h: ¬P` for `if h: P`, `¬(c = True)` for a `Bool` in a `decreasing` definition, nothing for a plain `Bool` elsewhere), and `decreasing`, `auto` and the generated equations see the nested `if`. Any other branch makes it a **step**: `(if c then e else ()); <the lines below>`, also the same term as written out; the branch is a `()` and the lines below run either way, knowing nothing new. `Fail.ensure c msg` returns `()`, so it is a step. A branch that fits `Empty` but not any type at all (`Fail.stop`, whose type is only `Empty`, or a result an instance picks by its type) is checked at `Empty`, as `Empty.absurd e`, so the block's type can't steer it into a program that returns. The trials are undone whole, and the one against `Empty` may not decide anything made before the line except what the condition, or the branch at any type, decides (the abilities it performs): in `x => (if c then x; …)` with `x`'s type unknown, it is a step and `x` a `()`. Outside a proof, a branch that is just `?` is a step. Running both readings gives the same effects and value (a branch that can't return never reaches the lines below), so nothing warns about which one was chosen.
- **In a proof** the line is always the case split (D4062), even with its branch still a `?`: `if h: n = 0 then Inl h` followed by `Inr arithmetic` is `if h: n = 0 then Inl h else Inr arithmetic`, and the lines below have `h: ¬(n = 0)`.
- **Errors.** A branch that gives a value and can return (`if xs.isEmpty then known`) is `E-TYPE-MISMATCH`, "expected `()`", with a note: an exit with a value keeps its `else`. Below a step, the binder of `if h: …` is `E-UNKNOWN-NAME`, and an `E-DECREASING` there points at the line, with a note that the branch can return so the condition isn't known false. `if done then ()` is `W-NO-EFFECT`. An `if` with no `else` anywhere else (a block's last line, an argument, brackets, a `let`'s value) is `E-PARSE` "expected `else`", with a note saying where it may be left out.
- **Layout.** The branch may be a block indented under the `if`. A line at the block's column that starts with `else` continues the `if`, as before; any other line there ends it.
- **Formatting.** `stitchwort fmt` prints the line as written, the branch below at 2 when it doesn't fit. The self-hosted formatter, `tools/fmt`, refuses a file with one: `if` lines are outside its proved slices (D4065).

(`examples/accept/if-line.sw`, `if-line-same-term.sw`, `if-line-does-nothing.sw`, `examples/reject/if-line-*.sw`.)

### `let … else`: a pattern, or another way out

A `let` line whose pattern may not match says what happens when it doesn't, after `else` (D4064, [proposals/early-exit.md](proposals/early-exit.md) §6):

```
def priceOf (prices: Map Text Nat) (item: Text): {Fail} Nat :=
  let Some price := prices.get item else Fail.fail "no price for ${item}"
  price * 2
```

- **Meaning.** `let p := e else x` followed by the rest of the block is `match e with | p => <the rest> | _ => x`: the same term, with the same hash, as that `match` written out, the pattern's arm first. The rest gets the pattern's names; `x` is the block's value when `e` doesn't match, so it may be a value (`let [x, .._] := xs else 0`) or a computation that can't return (`Fail.fail …`, `Abort.abort()`). `e` runs once, before either. `let p: T := e else x` annotates `e`, as `let p: T := e` does. In a proof the `match` refines the goal as any `match` does: below the line a variable `e` is the pattern. The lines below have the equation `e = p` for an `[auto]` argument, `byDecision` included, as an unnamed `match`'s arm has it ("The equation", under [`match`](#match)): `let Some first := xs.head else Fail.fail "empty"` then `make xs first`, with `[auto h: xs.head = Some first]`, checks (`examples/accept/match-auto-hidden-equation.sw`). So do `arithmetic`, `byComputing` and a record literal that leaves out a proof field: below `let Succ _ := xs.length else …`, `arithmetic` proves `1 ≤ xs.length`, and below `let Some first := xs.head else …`, `{ items = xs, first }` fills `isHead: items.head = Some first` (`examples/accept/let-else-closers-hidden-equation.sw`, `examples/reject/let-else-closers-hidden-equation-not-enough.sw`, `examples/reject/let-else-closers-hidden-equation-chain.sw`). A `match h: e with` written in the source whose `e` isn't in the goal or a hypothesis doesn't give `byComputing` its equation (only `arithmetic`, the literal and `[auto]` arguments use `h`). It has no name; for a proof that passes it on, write the `match` with `match h: e with`.
- **Only on a block's line.** An expression `let` (`(let p := e; body)`), a comprehension's `let` and `let p <- e` take no `else`: `let x <- o else 0` is `E-PARSE` ("a `let p <- e` can't have an `else`"), since `<-` already says what happens when `o` holds nothing.
- **Layout.** The `else` goes on the `let`'s line, or on an indented line below it; a value that starts on the line below the `let` may have its `else` lined up with it. A value that ends in an `if` needs brackets, as in Rust: `let Some v := if c then a else b else 0` is `E-PARSE`, and `let Some v := (if c then a else b) else 0` is fine. An `if` in the value that has no second `else` keeps its own, as before: `let x := if c then 1` with `else 2` on the next line is a plain `let`.
- **Warnings.** A pattern that matches every value (`let (a, b) := pair else 0`) can never take the `else`: `W-REDUNDANT`, "this `else` can never happen". Without `else`, a pattern that doesn't match every value stays `E-LET-REFUTABLE`, whose note now points at `else`.
- **Formatting.** `stitchwort fmt` keeps the `else` on the `let`'s line when it fits, else puts it below at 2. The self-hosted formatter, `tools/fmt`, refuses a file with one: `let … else` is outside its proved slices (D4065).

(`examples/accept/let-else.sw`, `let-else-same-term.sw`, `let-else-cannot-fail.sw`, `examples/goals/let-else-refines.sw`, `examples/reject/let-else-if-value.sw`, `let-arrow-else.sw`.)

### Facts from an effectful `let`: specs

A `let` (or a line run for its effects) of a call whose function has a **spec** gives the lines below the fact the spec states about the result ([proposals/effectful-let-facts.md](proposals/effectful-let-facts.md), stage 3):

```
def headOf (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Nat := first

def firstOf (xs: List Nat): {Fail} Nat :=
  let first := xs.head |> .orFail "empty"   -- below: xs.head = Some first
  headOf xs first
```

- **A spec** is the theorem `fSpec` beside the function `f` (`Option.orFailSpec` for `Option.orFail`), of the form `Effect.Always (x => P x) (f args)`: every result `f args` can finish with satisfies `P`. It is found by name, from the call's function however it was written (a dot call, a pipe, the full name). Std states them for `Fail.need`, `Option.orFail` (`option = Some x`), `Result.orFail` (`result = Ok x`), `Fail.ensure` (`ok = True`), `Text.toNatOrFail` and `toIntOrFail` (`text.trim.toNat = Some x`), and `InfiniteGraph.Search.orFail` and `orNone`. A program states one for its own function the same way (`theorem firstItemSpec ∀ (xs: List Nat): Effect.Always (x => xs.head = Some x) (firstItem xs) := …`).
- **The fact** is `P` at the `let`'s variable, bound unnamed as an unnamed `if`'s is: `auto` and `arithmetic` read it, and so does a record literal that leaves out a proof field (`{ items = xs, first }` for a field `isHead: items.head = Some first`; [Records](#records)), and goals list it as `_: P`, in the context's lines (`_: xs.head = Some first`; an unnamed `if`'s fact is `_: P` in the then-branch and `_: ¬P` below, as an unnamed match guard's is: `examples/goals/unnamed-facts-listed.sw`, D4089). It has no name, and none is needed to fill a field (D4088).
- **The term.** A line whose fact something below uses is `Effect.bindAlways c (fSpec args) (x _ => rest)`; one whose fact nothing uses is the plain `Effect.bind c (x => rest)`, the same term and hash as a call without a spec. Both run the same: `bindAlways` runs as `bind`, the proof erased. In a row whose divergence is a parameter (`{Fail | e}`) it is `Effect.bindAlwaysDv`, and in a partial definition (`{Fail, Partial}`) `Effect.bindAlwaysD`, the twins of the `bind` each row uses.
- **Where.** In any row with at least one ability: the call's own (`{Fail}`), a larger one (a `{Fail}` call in `{IO, Fail}`, whose fact `Effect.alwaysTranslate` carries over), one with a row variable (`{Fail | e}`, by `Effect.alwaysWidenIn`), and a partial one (`{Fail, Partial}`). A spec that isn't about the call (another function's, or not an `Effect.Always`) gives no fact, and the theorem gets the warning `L-SPEC-SHAPE`. Not yet: a bare `{e}` row, a call moved into or out of `{e}` (`liftIn`, `lowerIn`) or between partial rows (`mapSig`), a call whose argument performs (the argument is bound first), and `let … else`.

(`examples/accept/let-spec-facts.sw`, `examples/accept/let-spec-facts-lifted.sw`, `examples/goals/let-spec-fact-goal.sw`, `examples/goals/unnamed-facts-listed.sw`, `examples/reject/let-spec-not-fitting.sw`.)

### Logic notation: `in`, `<->` and `exists`

([proposals/logic-notation.md](proposals/logic-notation.md), D1200–D1211, D3458.) Four forms for statements about collections and logic, each with a Unicode spelling:

Typing the symbols: in VS Code and in the playground, `\` and a name (`\cup` `\cap` `\subseteq` `\supseteq` `\in` `\notin` `\forall` `\exists` `\to` `\iff` `\and` `\or` `\neg` `\le` `\ge` `\ne`) becomes the symbol. VS Code offers it as a completion; the playground replaces the name when you type Space (the space stays after the symbol) or Tab. The table is `editors/vscode/unicodeSymbols.json`.

- **`x in c`** (`x ∈ c`) is membership, a proposition: `List.Mem x xs` for a list, `NonEmptyList.Mem x xs` for a `NonEmptyList` (decided by `NonEmptyList.decMem`, so `∀ (x ∈ xs)` over one needs no `toList`; `examples/accept/bounded-quantifiers-nonempty.sw`), and `c.contains x = True` for a `Set`, for the keys of a `Map`, for a `Bag` (where `Bag.containsReads` reads it as a count of at least 1) or for the keys of a `BiMap`. Where a `Bool` is expected (`if x in seen`, `xs.filter (x => x in allowed)`, a test) it is decided, as any decidable proposition is: by `List.decMem` from the element type's `DecEq` for a list (its test is `xs.contains x`, so `if x in xs` and `if xs.contains x` are the same computation, and `List.memContains` is the reading of `contains`), and as `c.contains x` for a set, a map, a bag or a bimap. `set.insertNew x` is a set's `contains` and `insert` in one: `None` when `x in set`, otherwise `Some (set.insert x)` (`Set.insertNewNone`, `Set.insertNewSome`). **`x !in c`** (`x ∉ c`) is its negation (`Not`, or `Bool.not` as a `Bool`). Anything else on the right is `E-TYPE-MISMATCH` ("`in` needs a list, a non-empty list, a set, a map, a bag or a bimap on its right"). It sits with `=` and `<`, not associative: `x in xs && y in ys` needs no brackets, `x in xs = b` is an error. `!x in xs` is an error saying the `!` would apply to the element: write `x !in xs` or `!(x in xs)`. `in` is a reserved word. The lints `membership` and `membership-list` suggest it for `List.Mem x xs`, `s.contains x = True` and a `Bool` test `s.contains x` (see [Lints](#lints)).
- **`a ⊆ b`** is "every member of `a` is a member of `b`" (D3930, [proposals/set-operators.md](proposals/set-operators.md)): the proposition `∀ (x ∈ a) => x ∈ b`, the same term and hash as the long form, built in the elaborator (`crates/elab/src/subset.rs`). So it is proved and used as the long form is: `x member => …` proves it, a hypothesis `sub: a ⊆ b` is applied to a member (`sub x member`), and two compose (`x member => bc x (ab x member)`). Each side is anything `∈` takes on its right, and the two needn't be the same kind: `xs ⊆ seen` with a list and a set, `wanted ⊆ prices` with a set and a map's keys. **`a ⊇ b`** is `b ⊆ a`, turned round where it is read, so goals show `⊆`. Both sit at the comparisons' level and don't chain: `xs ++ ys ⊆ zs ∧ zs ⊆ ws` needs no brackets, `xs ++ ys ⊆ zs` being `(xs ++ ys) ⊆ zs`, and `a ⊆ b ⊆ c` is `E-COMPARISON-CHAIN` (write `a ⊆ b ∧ b ⊆ c`). `¬ a ⊆ b` would negate `a` alone, so it is `E-PARSE`: write `¬(a ⊆ b)`. Where a `Bool` is expected (`if asked ⊆ allowed`, a `filter`, a test) it is the test: `a.isSubset b` on two sets, and `a.all (x => x ∈ b)` with a list on the left, or a set against another kind; `Set.isSubsetReads` and `List.allReads` read those back as the proposition. A map, a bag or a bimap on the left has no test (`E-TYPE-MISMATCH`, naming `m.keySet ⊆ b` for a map and `m.toMap.keySet ⊆ b` for a bimap). `if h: a ⊆ b` names the proof, decided by the instances `Set.decSubset` (two sets) and `List.decSubset` (two lists, from the element type's `DecEq`); other pairs of kinds have no decision yet (`E-AUTO-NONE`). Only a condition that is the `⊆` itself is decided that way. Anywhere else the proposition is decided by the search, which finds these instances only while neither side computes; with a definition or a literal on a side it is `E-AUTO-NONE`: inside `∧` (`if h: xs ⊆ allowed ∧ n > 0`), under `¬` (`if h: ¬(xs ⊆ allowed)`), and through a `let` (`let ok := xs ⊆ allowed`, then `if ok`). With variables on both sides those work. SW-5767 is the fix, in the decision search. There is no ASCII token (D3932): the long form, or the named test, is the ASCII spelling. A side that is no collection is `E-TYPE-MISMATCH`, "`⊆` needs a list, a non-empty list, a set, a map, a bag or a bimap on each side". `(⊆ allowed)` and `(⊆)` are [operator sections](#operator-sections). `⊂` and `⊃` stay errors, since half of mathematics uses `⊂` for `⊆`: the note says to write `a ⊆ b ∧ a ≠ b` (`examples/accept/subset.sw`, `examples/reject/subset-*.sw`, `examples/goals/subset.sw`).
- **`a ∪ b`** and **`a ∩ b`** are a union and an intersection (D3931, [proposals/set-operators.md](proposals/set-operators.md)): `Union.union a b` and `Intersect.intersect a b`, through two interfaces with laws (`std/Set/Operators.sw`, `import Std (Union, Intersect)` to name them). `Union` has `union` and the laws that its order and grouping don't matter and that `a ∪ a = a` (`unionAssoc`, `unionComm`, `unionSelf`); `Intersect` has `Union` as its parent, `intersect`, its order and grouping laws, and the two absorption laws `a ∪ (a ∩ b) = a` and `a ∩ (a ∪ b) = a`. `Set` is an instance of both (`Set.instUnion`, `Set.instIntersect`, with the laws `Set.unionAssoc`, …, `Set.intersectAbsorbs`), and with a global instance the operator is the instance's function applied, as `+` on `Nat` is `Nat.add`: `a ∪ b` on two sets is `Set.union a b` and `a ∩ b` is `Set.intersect a b`, the same terms and hashes, so every lemma about those applies (`Set.containsUnionIff`). Goals print `Set.union a b` (and `Union.union a b`) as `a ∪ b`, whichever way it was written. Both sides have one type, as for `++`: the left is inferred (or checked against what is expected) and the right checked against it, so `Set.empty ∪ s` works. A type of your own gets the operators with an instance (`instance Tags.instUnion: Union Tags := { union = Tags.union, unionAssoc = …, … }`), and a generic function over `[auto u: Union s]` can use the laws. `Map` has no instance, and the law is why: `Map.union` keeps the first map's value where both have a key, so `m1 ∪ m2` is `E-INSTANCE-NONE` with a note saying so and naming `a.union b`, `a.unionWith b f` and `∪` on the `keySet`s; nor has `List` (`xs ++ ys` isn't `ys ++ xs`; the note names `++` and `xs.toSet ∪ ys.toSet`). Precedence: `∩` binds tighter than `∪` (as `&&` than `||`), both group to the left, and both sit between `++` and `+`: `x ∈ a ∪ b ∩ c` is `x ∈ (a ∪ (b ∩ c))`, `a ∪ b ⊆ c` is `(a ∪ b) ⊆ c`, and `s.insert x ∪ t` needs no brackets. `(∪)`, `(∪ extra)` and `(t ∩)` are [operator sections](#operator-sections). There is no ASCII token (D3932). `∖` and `∅` stay errors, naming `Set.difference` and `Set.empty` (`examples/accept/set-operators.sw`, `examples/reject/union-map.sw`, `examples/reject/union-list.sw`).
- **`p <-> q`** (`p ↔ q`) is `Iff p q`. Not associative (`p <-> q <-> r` is an error), looser than `&&` and `||`, tighter than `->`: `p && q <-> r` is `(p && q) <-> r`, and `p <-> q -> r` is `(p <-> q) -> r`.
- **`exists (x: T) => P`** (`∃ (x: T) => P`) is `Exists T ((x: T) => P)`; several parameters, `exists (x y: Nat) => …`, nest one `Exists` each. Like a lambda it takes everything to its right, and like one it may start an expression, the right side of `<->`, the last operand of `&&` or `||`, or the operand of `!` (`¬`); elsewhere it needs brackets. After `¬`, as in Lean, it still takes everything to its right: `¬∃ x => P x ∧ Q x` is `¬(∃ x => P x ∧ Q x)`, `a ∧ ¬∀ x => P x` is `a ∧ ¬(∀ x => P x)`, and to end it sooner, bracket the negation, `(¬∀ x => P x) ∧ Q` (SW-6252, `examples/accept/not-quantifier.sw`). After a single `.`, `exists` is an ordinary name (a field or method called `exists`), not the keyword, as every keyword is ([Records](#records), `e.name`).
- **`forall (x: T) => P`** (`∀ (x: T) => P`) is the dependent function type `(x: T) -> P`, the same term, so it says "for all" (D3458). The parameters are a lambda's without patterns: `(x y: T)`, implicit `[a: Type]` and `auto` ones, or a bare name whose type is inferred (`∀ n => n + 0 = n`); each group is one function type, as `(x y: T) -> P` is. The body takes everything to its right, so `∀ (n: Nat) => n > 0 -> P n` is `(n: Nat) -> (n > 0 -> P n)`, and the form goes where `exists` may. Lean's and Rocq's `∀ x, P` is `E-PARSE`, naming `=>` (`examples/reject/logic-unicode-forall.sw`); so are a pattern parameter and a default. House style: `∀` for a quantified hypothesis (`(h: ∀ (x: a) => p x)`) or a quantifier that is part of a statement; a theorem's own variables and the premises its proof names go before the colon (`theorem timesOne ∀ (n: Nat): n * 1 = n := match n with | Zero => … | Succ k => …`, D3470, D3471), not as a `∀` after it; the header of a theorem with explicit parameters says `∀` (or `forall`) right before them, `theorem leTrans ∀ (a b c: Nat) (h: a ≤ b): …` (D3472). That `∀` is cosmetic: the parser accepts it on any theorem (and refuses it on a `def` or an instance, which have none), the term and its hash are those of the header without it, and `stitchwort fmt` adds it to every theorem with an explicit `(…)` parameter and leaves it off a header whose parameters are all implicit (`theorem notTrans [a b: Bool]: …`); and a function type that isn't a proposition stays an arrow. `def`s keep their arms. Two warnings keep the style (they are in `check` and the editor, and the trees have none): `L-THEOREM-BINDERS` on a theorem whose statement starts with `∀` and that `stitchwort sweep theorem-binders` would convert (a `∀` after a premise, `P → ∀ (k: Nat) => …`, isn't one: moving `k` would change the hash), with the quick fix "Move ∀ variables before the colon" (`examples/accept/theorem-forall-warning.sw`); and `L-FORALL-ARROW` on `(x: T) -> P` where `P` is a proposition over a type and `x` occurs in it, with the quick fix "Write ∀ instead of ->" (`examples/accept/arrow-forall-warning.sw`). An arrow whose variable nothing uses, an implication with a named proof (`(h: p) -> q`) and a function type to a type don't warn. After a `.`, `forall` is an ordinary name.
- **Bounded binders** (D3841, D3842): after `forall` or `exists` (`∀`, `∃`), a binder may name the collection its variable ranges over instead of its type. `∀ (x ∈ c) => P` is `∀ (x: _) => x ∈ c → P`, and `∃ (x ∈ c) => P` is `∃ (x: _) => x ∈ c ∧ P`: the same terms and hashes, lowered in the syntax crate, so a proof is the long form's (`x mem => …` for the `∀`, `(x, mem, p)` for the `∃`). The variable's type is a hole, solved from the range through `x ∈ c` as for any membership: a list's element type, a set's, a map's keys, a bag's items or a bimap's keys (D1201), `Nat` for a range `a ..< b` (which `arithmetic` reads as bounds), and a literal's numerals default to `Nat`. The written type goes inside, `∀ ((x: Int) ∈ [1, 2]) => P` (`(x: T ∈ c)` already means a proof named `x` of `T ∈ c`). The ASCII spelling is `forall (x in c) => P`. Several binders nest left to right, each its own variable and premise, so a later range may mention an earlier variable (`∀ (row ∈ grid) (cell ∈ row) => …`), `(a b ∈ c)` is `(a ∈ c) (b ∈ c)` (any number of names, in a `∀` or an `∃`, with or without a written type: `((a b: Int) ∈ c)`; the same terms and hashes, since each name gets its own copy of `c` under the binders before it, which is fine for a proposition, nothing being evaluated; `stitchwort fmt` merges adjacent binders over the same written range into one, as it merges `(a: Nat) (b: Nat)`, SW-6872), and they mix with ordinary binders in any order (`∃ (n: Nat) (x ∈ xs) => …`). A bounded binder is explicit and binds names: `[x ∈ xs]`, a pattern (`((a, b) ∈ pairs)`, `E-PARSE` with the two ways to write it), and another relation (`(n < 10)`, `(x ∉ xs)`, `E-PARSE` naming `∈`) are errors, as is `->` after the binders (`E-PARSE`, naming `=>`). A range that isn't a collection, and a type nothing fixes (`∀ (x ∈ []) => …`), get the usual errors with a note for the bounded binder (`examples/accept/bounded-quantifiers.sw`, `examples/reject/bounded-*.sw`). Goals, hovers and messages print the bounded form back (D3843), whichever way the source was written: `∀ (x: Nat) => x ∈ xs → P` shows as `∀ (x ∈ xs) => P` and `∃ (x: Nat) => x ∈ xs ∧ P` as `∃ (x ∈ xs) => P`, when the premise follows its variable directly, nothing uses its proof (a named `(h: x ∈ xs) →` that `P` mentions stays as it is), and `xs` doesn't mention `x` (`examples/goals/bounded-quantifiers.sw`). The self-hosted formatter (`tools/fmt`) refuses a file with one (SW-5398).

Precedence, loosest first:

| Level | Operators | Grouping |
|---|---|---|
| 1 | `x => e`, `exists (x: T) => P`, `forall (x: T) => P` | take everything to the right |
| 2 | `->` | right |
| 3 | `<->` | none |
| 4 | `\|\|` | right |
| 5 | `&&` | right |
| 6 | `=` `!=` `==` `<` `<=` `>` `>=` `in` `!in` `⊆` `⊇` | none |
| 7 | `\|>` | left |
| 7.5 | `..<` `..=` | none |
| 8 | `++` | right |
| 8.3 | `∪` | left |
| 8.6 | `∩` | left |
| 9 | `+` `-` | left |
| 10 | `*` `/` `%` | left |
| 11 | prefix `!` `-` | |
| 12 | application, `.` | |

**Unicode spellings** (D1200). Each is the same token as its ASCII form; the formatter keeps whichever was written (D1209), and a proof written either way has the same hash:

| ASCII | Unicode | | ASCII | Unicode |
|---|---|---|---|---|
| `in` | `∈` | | `!` | `¬` |
| `!in` | `∉` | | `<=` | `≤` |
| `->` | `→` | | `>=` | `≥` |
| `<->` | `↔` | | `!=` | `≠` |
| `&&` | `∧` | | `exists` | `∃` |
| `\|\|` | `∨` | | `forall` | `∀` |
| `<-` | `←` | | `<<` | `∘` |

`⊆` and `⊇` are not in the table: they are operators of their own with no ASCII token (D3932), so the lexer's alias list (`UNICODE_ALIASES`) leaves them out.

#### Proof tuples: building and opening `∃` and `∧`

([proposals/proof-tuples.md](proposals/proof-tuples.md), D3631, D3632.) A tuple where a proof of `p ∧ q` or `∃ (x: T) => p x` is wanted is that proof's constructor: `(a, b)` is `Both a b` or `Witness a b`. Tuples nest to the right, as the chain does, so `(7, big, square)` proves `∃ (n: Nat) => n > 2 ∧ n * n = 49`: one part per binder and per conjunct, in the order written. The term is exactly the one `Witness 7 (Both big square)` gives, so a proof keeps its hash whichever way it is written (`hash_stability::proof_tuples_hash_as_witness_and_both`). The expected type is read after computing it, so a definition that unfolds to a chain (`def Square (m: Nat): Prop := ∃ (n: Nat) => …`) takes a tuple too.

```
theorem small: ∃ (n: Nat) => n > 2 ∧ n * n = 49 := (7, byDecision, byComputing)

match lemma xs with
  | (n, big, square) => …          -- a `match` arm
let (n, big, square) := lemma xs   -- a `let`, in a proof the one-arm `match`
(a, b) => …                        -- a lambda's parameter
match | (a, b) => …                -- a clause lambda
| (a, b), ys => …                  -- a definition's arm
let ((a, b), c) := h               -- `(p ∧ q) ∧ r`: a chain on the left nests visibly
let (_, rest) := h                 -- the last part stands for the rest: `rest: q ∧ r`
```

- **A pattern is read by the type it meets when the arm is checked**, not when the arms are compiled, so it works where that type is only known later: a later column of a `match` on several values whose type is `∧` or `∃` once the earlier ones are split (`match items, small with | [_, ..rest], (_, others) => …`, with `small: AllSmall items` an `∧` only for a `Cons`); a test fact, through its reading, as `Both` does (`let (x, _) := h` with `h: (a && b) = True`); and a lambda's parameter whose type is a proposition the arguments after it fix (`applyP ((_, b) => b) h`): the lambda is checked again after them. The tree is the same either way, since `Pair`, `∧` and `∃` each have one constructor of two fields (SW-3566; `examples/accept/proof-tuple-later-column.sw`, `proof-tuple-test-fact.sw`, `proof-tuple-prop-unknown.sw`).
- **With nothing expected**, a tuple whose first part is a proof proves `∧`: `let both := (b, a)` has type `q ∧ p`. A pair's parts are never proofs, so this can't be mistaken for one; a second part that is data is `E-TYPE-MISMATCH`. An `∃` can't be worked out this way, since a witness and a proof fit many statements: `(7, h)` with nothing expected is `E-CANNOT-INFER`, asking for the type.
- **Too many parts** is `E-TUPLE-PARTS`, counted from the outside and listing what each part of the goal is ("1. a value for `n`, 2. a proof of `2 < n`, 3. a proof of `n * n = 49`"). Too few isn't an error by itself, since the last part stands for the rest; if it fails, a note says it had to prove all of the rest. A tuple pattern with too many parts meets a part that is neither a pair nor a proof of `∃` or `∧`: `E-TYPE-MISMATCH`, with a note saying so.
- **Patterns** are read by the type of what they match: on a pair `(p, q)` is still `MkPair p q`. A pattern `let` on a proof of `∧` is projections through `And.left` and `And.right`, as `let Both a b := h` is, in a proof too (see [Pattern `let`](#patterns-in-let-and-lambdas)); on a proof of `∃`, which has no projections, it is the `match` (`Witness` written out is the same).
- **Not covered**: records and other one-constructor types (D3632: name their fields), `↔` (a record, `{ forward = …, backward = … }`), and `∨` (two constructors, so `match`). Taking a witness out of a proof as data is `E-PROP-ELIM`, as with `Witness`. A tuple whose type isn't known yet when it is checked (an argument to an unknown parameter type) is read as a pair, or as `∧` when its first part is a proof; give the type for an `∃`.
- **Tools and the formatter**: a missing case of a proof is written as the tuple that would match it (`E-NONEXHAUSTIVE`: "in the case `(_, _)`"), not `Witness _ _`. `stitchwort fmt` fills the lines of a tuple pattern made only of names and `_` (as many as fit) instead of one a line, so opening a long chain stays short.
- **Projecting**: `h.left` and `h.right` on a proof of `∧`; for one part of a longer chain, `let (_, _, c) := h`. `Witness` and `Both` remain as the constructors, for where a function is wanted (`hs.map (Witness x)`).

Examples: `examples/accept/proof-tuples.sw`, `examples/accept/and-tuple.sw`, `examples/reject/proof-tuple-*.sw`.

Other symbols get an error naming the replacement: `⇒` (`=>` for a lambda or match arm, `->` or `→` for implication), `λ` (`x => e`), `⇔` (`<->`), `≡` (`=`), `∖` (the `Set` function to call: `Set.difference a b` or `a.difference b`), `⊂` and `⊃` (`a ⊆ b ∧ a ≠ b`), `ℕ` (`Nat`), and so on (`crates/syntax/src/lexer.rs`, `UNSUPPORTED`). There is no user-defined notation (D1207).

**Printing** (D1204, D1211, D3458). `∀ (x ∈ a) => x ∈ b` prints as `a ⊆ b`, whichever way it was written, when `b` doesn't mention `x` (D3930); `a.isSubset b = True` is a different term and prints as itself. Goals and messages show a statement's connectives in Unicode (`∧` `∨` `¬` `≠` `≤` `∈` `∉` `↔` `→`, `∃ (x: T) => P`), whichever spelling the source used, and a `Bool` computation in ASCII (`(n <= limit) = False`, `a && b`), so the two can be told apart. A function type whose result is a proposition prints as `∀ (x: T) => P`: one `∀` for a run of binders the result uses (and implicit ones), neighbours of the same type grouped, `∀ (a b: Nat) => a + b = b + a`; an unused binder is an implication, so `∀ (n: Nat) => n > 0 → P n`. A result counts as a proposition when its form shows it: an equation, a type declared in `Prop`, or a call of a definition whose type ends in `Prop`. A goal's printer also knows the types of the variables in its context, so a variable whose type ends in `Prop` (`p: Nat → Prop`) applied to arguments counts too: `∀ (n: Nat) => p n` (SW-2592). A message has no such types, so there `(x: a) → p x` stays an arrow; so does `(n: Nat) → Vec n` anywhere. Dot calls and `++` print as the source writes them (SW-1674). Comparison on `Nat`/`Int` under a binder may show unfolded (`Nat.leq k y = True`), as before.

**In a `rewrite`.** A bare `in` ends a `rewrite` rule, so that the old spelling `rewrite h in t` is `E-PARSE`, "write `then`, not `in`, after `rewrite`" (D3648); a membership test in the rule needs brackets, `rewrite h (3 in xs) then byComputing` (`examples/reject/logic-in-rewrite-rule.sw`). A membership test as the body needs none: `rewrite h then x in xs`.

Examples: `examples/accept/logic-notation.sw`, `examples/goals/logic-notation.sw`, `examples/reject/logic-*.sw`.

### Pipe forward `|>`

`x |> f` is `f x`, and `x |> f a b` is `f x a b`: the value on the left becomes the **first** explicit argument, which is where dot notation puts it too (`x.f a b`). That's why the library puts the main argument first (`List.map xs f`, `List.sum xs`), so a pipeline reads in the order things happen:

```
def total: Nat :=
  people
    |> List.map (p => p.age)
    |> List.sum
```

The house form writes the same pipeline with dot calls and a method section: `people |> .map .age |> .sum`.

**Library convention:** in a function that takes a main value (the collection, optional or text being operated on) plus other arguments, the main value comes **first**, then the other arguments, then any function arguments last (`xs.foldLeft 0 (acc x => acc + x)`, which suits a lambda that spans lines). Dot notation, a pipe, a method section and the prefix call then all agree: `xs.map f`, `xs |> List.map f`, `xs |> .map f` and `List.map xs f` are the same call. A function of two values of its own type is named so that `x.f y` reads as a sentence, with the subject first: `t.startsWith p`, `a.sub b`, `xs.append ys`, `p.isPrefixOf t`. Pipes are not the same as in F#, OCaml, Elm or Haskell, which pipe into the last argument; they follow Gleam and Elixir.

It binds tighter than the comparisons, `in`, `&&`, `||` and `<->`, looser than `++`, arithmetic and application, and groups to the left, as in Elixir and Gleam: `x |> f |> g` is `(x |> f) |> g`, `a + b |> f` is `(a + b) |> f`, `xs |> List.sum = 6` is `(xs |> List.sum) = 6`, `a && xs |> .length == 4` is `a && ((xs |> .length) == 4)`, and `x |> f -> T` is `(x |> f) -> T`. Piping a comparison or a conjunction needs brackets: `(a == b) |> f`.

- **Layout.** A line may start with `|>` to continue the expression, if it's indented at least as far as the line the expression starts on, even at the enclosing block's own column (as `then` and `else` may). `|>` is its own token, so it never clashes with the `|` of arms and alternatives. After a `match`, a `|>` line at or right of the last alternative's `|` continues that alternative's body (the last alternative takes what follows, as with any operator); one further left, but at least at the `match` line's column, pipes the whole `match`.
- **A lambda on the right** takes the rest of the expression: `x |> y => f y |> g` is `x |> y => (f y |> g)`, which means the same as `(x |> y => f y) |> g`.
- **The left side is checked first**, and its type is unified with the function's first explicit parameter before the other arguments are checked. So `people |> List.map (p => p.name)` knows `p: Person` when it reaches the lambda (`List.map people (p => p.name)` works the same way, since `people` comes first). A value of the wrong type is `E-TYPE-MISMATCH`, pointing at the function: "`|>` passes the value as the first argument of `List.map`, which takes `List a`; the value before `|>` has type `Text`". A function whose first explicit parameter isn't of the value's type is the same error: there is no search for a later one.
- **The left side runs first** when it performs operations, then the right side's arguments, then the call: `say "left" 1 |> add (say "right" 2)` prints `left`, then `right`.
- **A number literal on the left** is just `f 5`: it takes its type from `f`, as an argument would.

Implicit and `auto` arguments, named arguments and constructors work on the right as in a normal call; the value on the left fills the first explicit parameter they leave free (`5 |> clampTo (high := 3) (low := 0)` is `clampTo 0 3 5`, with `value` the one parameter left).

### Composition `∘` and `>>`

`g ∘ f` is `g` after `f`: `Function.compose g f`, a std function loaded with the core (`def Function.compose (g: b → {e} c) (f: a → {e} b): a → {e} c := x => g (f x)`; the operators need no import, its name and lemmas `import Std (Function)`), so `(g ∘ f) x` is `g (f x)` by computing. `g << f` is the same token in ASCII, and forward composition `f >> g` is the same term as `g ∘ f`, the way `a > b` is `b < a` (D3847, D3848). Goals and messages show `g ∘ f` however it was written, and `(g ∘ f) x` applied.

```
xs.map (show ∘ score)                  -- xs.map (x => show (score x))
lines.map (parse >> validate >> show)  -- in the order they run
```

- **Precedence.** Tighter than `*` `/` `%` (so than `++`, `|>`, the comparisons and the connectives), looser than a prefix `-` or `!` and application: `g ∘ f x` is `g ∘ (f x)`, so applying a composite needs brackets, `(g ∘ f) x`; `g ∘ f = id` is `(g ∘ f) = id`; `!p ∘ q` is `(!p) ∘ q` (write `not ∘ q`); `a + g ∘ f` adds a function, a type error.
- **Grouping.** `∘` and `<<` group to the right, `>>` to the left, giving the same term: `h ∘ g ∘ f` is `h ∘ (g ∘ f)`, and `f >> g >> h` is `(f >> g) >> h`, which is also `h ∘ (g ∘ f)`. Mixing the directions without brackets is `E-PARSE` (`examples/reject/composition-mixed-directions.sw`). Since `f >> g` is `g ∘ f`, `g` is the left operand and evaluated first, as for `>`; only an operand that performs something could show it.
- **Pipes.** `x |> g ∘ f` is `(g ∘ f) x`: the composite is applied to the value, not given it as a first argument. `x |> f >> g` reads in run order.
- **Sections.** A method section that starts the expression stops before the operator, since the operands are functions: `(.name ∘ parse)` is `(x => x.name) ∘ parse`, an exception to [D1192](#method-sections). Operator sections work: `(∘ f)` is `g => g ∘ f`, `(g ∘)` is `f => g ∘ f`, `(>> g)` and `(f >>)` likewise, and `(∘)` is `g f => g ∘ f`. Called in place, `(∘) double succ 3` is `8`, and `(∘) double` is `f => double ∘ f`: a lambda called in place takes its parameters' types from the arguments that are names, fields or calls (SW-5451, `examples/accept/higher-order-in-place.sw`).
- **Layout.** A line may start with `∘`, `<<` or `>>` to continue the expression, as with the other infix operators, so a long forward chain breaks before each `>>`.
- **Effects.** Either function may perform abilities, which the composite then performs: with `parse: Text → {Fail} Nat`, `double ∘ parse` is a `Text → {Fail} Nat`, the pure function first or not.
- **Laws.** In the core, all by computing: `Function.composeApply` (`(g ∘ f) x = g (f x)`), `Function.composeAssoc`, `Function.idCompose` and `Function.composeId`. An equation between functions proved pointwise uses `Quot.funext` (`import Std (Quot)`).

Examples: `examples/accept/composition.sw`, `examples/goals/composition-printed.sw`, `examples/reject/composition-in-arithmetic.sw`, `examples/reject/composition-after-method-section.sw`. Design: [composition.md](proposals/composition.md).

### Method sections

`.f args` is `x => x.f args`: dot notation with the receiver left out.

```
people.map .name                    -- people.map (p => p.name)
people |> .map .age |> .sum         -- (people.map (p => p.age)).sum
ls.map (.split ',')                 -- ls.map (l => l.split ',')
```

- **Chains and arguments.** `.name.length` is `x => x.name.length`. Arguments after the head section belong to it: `.drop 1` is `x => x.drop 1`. As an argument a section takes none, so bracket it: `List.map people .name`, `people.map (.greet "Hi")`. Like `e.name`, the receiver is the function's first explicit argument (`.split ','` is `t => Text.split t ','`).
- **The space rule.** A section follows a space (or a bracket, or starts the expression): `f p .name` is `f p (.name)`, while `p.name` is still a field access. `p. name` is still an error, and so are `.Name` and `.1`.
- **Keyword names.** A keyword right after the `.` is the member's name, as in a dot call: `isos.map (.then back)` (SW-6271).
- **The lint.** `method-section` (a hint) finds a lambda that only calls a dot chain on its parameter, `p => p.name.length`, `l => l.startsWith "a"`, `p => p.id == id`, and its fix writes the section.
- **Pipe.** `xs |> .drop 1` is rewritten by the parser to exactly `xs.drop 1`, with no lambda, so `xs |> .drop 1 |> .sum` is `(xs.drop 1).sum`.
- **Layout.** A section can't start a continuation line as an argument: in `foo xs` followed by an indented `.map f`, the `.map f` would read as another argument of `foo`, so it's a parse error ("a line can't start with a method section"), with a note pointing to `|> .map f` or `(.map f)`. A line starting `|> .map f` is fine.
- **Checking.** A section is a lambda, so it's checked like one: against the function type expected of it (`people.map .name`, `apply .length "abc"` for `apply (f: Text -> Nat)`), after a pipe's left side, or against an annotation (`(.drop 1: List Nat -> List Nat)`). Where what it takes isn't known yet, the section waits for it, whole, and is checked once something says it ([postponement.md](proposals/postponement.md), K3): a later argument (`List.map .position ds`, or a section placed before the list it's applied to), what it's applied to (`let g := .drop 1` then `g xs`; `(.length) "abcd"`, whose result the expected type gives), or anything later in the declaration. It's then the term it is when its argument's type is known from the start, the partial application below included.
- **The partial application.** Where the receiver is the function's only explicit parameter and the section has no arguments, the section is not a lambda but the function `T.f` itself: `.snd` is exactly `Pair.snd` and `.isZero` is `Dial.isZero`, so `xs.any .snd` and `xs.any Pair.snd` are the same term, and a proof that restates a program's expression with the qualified name (`match e: Vec.any Pair.snd next with`) still finds it. A section with arguments stays a lambda: `.sub 3` is `x => Nat.sub x 3`, `.addNat 3` is `x => Mod.addNat x 3`. Implicit arguments are inserted as for the qualified name. A section with chained fields (`.name.length`), or whose arguments don't fit until the receiver's type is fixed, is a lambda too.
- **To the end of the expression (D1192).** A section that *starts* an expression (after `(`, `,`, `:=`, `=>`, `then`, `else`, `|>`) takes the whole expression, operators included: `(.id == id)` is `x => x.id == id`, `(.trim != "")` is `x => x.trim != ""`, `(.fst + 1)` is `x => x.fst + 1`, `(.fst -1)` is `x => x.fst (-1)` (a negative argument, not a subtraction: write `(.fst - 1)` for that), `(.items |> List.sum)` is `x => x.items |> List.sum`. Every binary operator counts (`+ * ++ == != < <= > >= && || in !in <->`) but composition: `(.name ∘ parse)` composes the section ([Composition](#composition--and-)). After a pipe, a section takes the operators tighter than `|>` (`xs |> .show ++ "!"` is `xs.show ++ "!"`), and a comparison after it compares the result: `xs |> .sum == 6` is `xs.sum == 6`. It's exactly the written-out lambda, the same term. As an argument a section still takes nothing: `f .a == b` is `(f .a) == b`. The section's argument is used once, at the start; a second section in the same expression is a separate function (`(.isZero || .isEven)` is `x => x.isZero || (.isEven)`, a type error whose note says to write the lambda). Operands run each time the function is called, as in a lambda.
- **`_.name`.** `_` is a hole, not a parameter, so `.count _.isZero` is `E-CANNOT-INFER` with the ordinary "can't tell what the value is" message and no special help (D1194). There is no placeholder for a function's argument, `_`, `it` or `$0` (D1196).
- **Unknown receiver.** A section whose argument's type nothing ever says (`let g := .drop 1` with `g` never applied) is `E-CANNOT-INFER` at the end of its declaration ("can't tell what `.drop` is applied to"), with a note suggesting a pipe, passing it where a function type is known, or an annotation.
- **No such function.** The ordinary dot-notation error: `xs |> .dorp 1` is `E-UNKNOWN-FIELD`, "`List` has no field or function `dorp`", with a "did you mean `drop`?" note. A name other languages use for something std spells differently gets the std name instead, by a table in `crates/elab/src/scope.rs` (`List.size` suggests `List.length`, `Char.isLower` suggests `Char.isAsciiLowercase`); the same for `T.name` with no function in `T` (`E-UNKNOWN-NAME`). Only names that exist are suggested.
- **Effects.** It follows lambda rules: `IO.readAllLines() |> .map (.split ',') |> .length` works in a `{IO}` function.

Examples: `examples/accept/method-sections.sw`, `examples/accept/section-unknown-receiver.sw`, `examples/reject/section-never-applied.sw`, `examples/reject/section-no-such-function.sw`, `examples/reject/section-on-next-line.sw`, `examples/accept/method-section-partial.sw`, `examples/reject/section-underscore.sw`. Design: [method-sections.md](proposals/method-sections.md), [anonymous-lambdas.md](proposals/anonymous-lambdas.md); examples for the end-of-expression form: `examples/accept/lambda-sections.sw`, `examples/reject/section-twice.sw`.

### Operator sections

An operator in brackets with one operand left out is a function of that operand (D1193), and an operator alone is a function of two (D1195). Haskell's sections, with `-` excluded.

```
xs.findIndex (== 'S')        -- x => x == 'S'
xs.filter (> 3)              -- x => x > 3
xs.map (10 +)                -- x => 10 + x
xs.map (++ "!")              -- x => x ++ "!"
xs.foldLeft 0 (+)            -- a b => a + b
rows.foldLeft True (&&)      -- a b => a && b
cs.filter (in vowels)        -- c => c in vowels
```

- **Which operators.** `+ * / % ++ = != == < <= > >= && || in !in <-> << >>` and their Unicode spellings (`∈`, `∉`, `↔`, `∧`, `∨`, `≤`, `≥`, `≠`, `∘`), `⊆` and `⊇` (`(⊆ allowed)` is `a => a ⊆ allowed`), and `∪` and `∩` (`(∪ extra)` is `s => s ∪ extra`, `(∪)` is `a b => a ∪ b`): `(∘ f)` is `g => g ∘ f`, and `(∘)` is `g f => g ∘ f`. `|>`, `->` and `=>` are not operators in this sense: `(|> f)` would just be `f`.
- **`-` is not a section.** `(- 1)` and `(-1)` are the number; for the function write `(.sub 1)` or `(x => x - 1)`. `(k -)` is a parse error too. The bare `(-)` is subtraction, `a b => a - b`.
- **One operand, binding tighter.** The operand of `(op e)` or `(e op)` must bind tighter than the operator (`||` takes a whole `&&` chain), so `(+ 1 + 2)` and `(a + b *)` are errors with a note to add brackets: `(+ (1 + 2))`, `((a + b) *)`.
- **A lambda.** A section is exactly the lambda, the same term; `a > b` is `b < a`, so `(> 3)` is `x => 3 < x`. The type of the argument comes from where the section is used, as for a lambda, so `let f := (+ 1)` needs an annotation. A bare operator is a two-parameter lambda: `foldLeft 0 (+)` works where `(a b => a + b)` does.
- **A comparison gives a `Bool` where nothing says otherwise (SW-930).** `a < b` is a proposition, decided into a `Bool` where a `Bool` is expected. A section that compares with `<`, `<=`, `>` or `>=` (`(<)`, `(> 3)`, and a method section such as `(.fst <= 2)`) whose result type nothing has fixed yet, as when it's passed to a generic `zipWith` or `map`, is the `Bool` comparison: `depths.zipWith (depths.drop 1) (<) |> .count (deeper => deeper)` counts the increases. Where a proposition is expected (`List.All (< 5) xs`) it is the proposition. Only here does a section differ from its written lambda, `(a b => a < b)`, which stays a proposition (examples/accept/section-comparison-bool.sw).
- **Not a placeholder.** The missing operand is always at the edge. For a missing value in the middle write the lambda (D1196).

Examples: `examples/accept/lambda-sections.sw`, `examples/reject/section-minus-is-negation.sw`, `examples/reject/section-operator-chain.sw`, `examples/reject/section-operand-too-loose.sw`. Design: [anonymous-lambdas.md](proposals/anonymous-lambdas.md).

### `match`

`match` takes apart one or more values in an expression, with the same patterns as arms:

```
def describe (xs: List Nat): Text :=
  match xs with
    | []         => "empty"
    | [x]        => "one"
    | _          => "many"

def zipLen (xs: List Nat) (ys: List Nat): Nat := 1 + match xs, ys with
  | [_, ..a], [_, ..b] => zipLen a b
  | _, _ => 0
```

The alternatives start with `|`, lined up one under another and further right than the line the `match` starts on. A `match` may also be written on one line: `match n with | Zero => 0 | Succ k => k`. Several scrutinees are separated by commas, and each alternative has one pattern for each. Branches may be several lines, as in a `handle`. Alternatives are tried from top to bottom, and together they must cover every case (`E-NONEXHAUSTIVE`). A `match` that doesn't say what happens for some constructors is told every one it leaves out; see "Missing cases" below.

Patterns are those of arms: variables, `_`, numbers, constructors, tuples, record patterns and `()`. As in arms, an alternative with a `()` pattern and no `=> body` is absurd (`| Rock, ()`: see [Declarations](#declarations)), and `()` with a body is the unit pattern (on another type, the `E-TYPE-MISMATCH` says to leave out the `=>`: `examples/reject/absurd-arm-with-body.sw`). Absurd alternatives sit on lines of their own: on one line, `| Paper, () | Scissors, ()` reads `() | Scissors` as an or-pattern. A `match` can also be used in a signature (`def Pick (b: Bool): Type := match b with | True => Nat | False => Text`), and may be nested in a branch.

There are two translations. If the `match` is the whole right-hand side of a definition, and every scrutinee is an unnamed parameter that its patterns haven't already taken apart, the `match` becomes part of the definition's case tree, as if you had written more arms. Any other `match` becomes a generated definition, named after the definition it is in (shown as `owner.%match1`, though error messages say "this `match`"), which takes the values it needs from the surrounding code and is called where the `match` was. A scrutinee that is a variable is refined in the branches, and so is everything whose type mentions it. A scrutinee that is any other expression is generalised: wherever it appears in the expected type, it's replaced by the pattern of the branch.

`match h: e with` gives each branch an equation `h` about the original expression, such as `h: length xs = Zero` in the `Zero` branch. The expression is also generalised in the expected type, even when `e` is a variable. A `match` with a name is always generated as a definition. In a definition with `decreasing`, a recursive call in an arm gets the equation without the name, and `f.unfold` leaves it out ([`decreasing`](#decreasing), stage 2).

What a generalised `match` (an expression scrutinee, or any named one) replaces:

- **The goal, as written first.** Every occurrence of the scrutinee in the expected type is replaced by the pattern of the branch. The expected type and the hypotheses are first searched as written (the form goals are printed in, calls kept as calls): a subterm with the scrutinee's head is an occurrence if it is equal to it up to computation, without solving any unknown, so `xs.map (f a)` is found where the goal has `xs.map (y => f a y)` (AoC 2020 day 19). Then the branches' goals keep the calls: after `match e: flag` on `(if flag then double a else 0) = …`, the `True` branch is `double a = …`, not `a + a = …`. That result is used only if it replaces every occurrence the search below would, and differs from it only in occurrences written differently; otherwise the `match` replaces exactly what it did before (`examples/accept/match-as-written.sw`, [goal-as-written.md](proposals/goal-as-written.md) stage 2). Where the scrutinee is only inside a call, only the calls it is inside are unfolded next, under the same check: a call is opened if its arguments mention the scrutinee's variables and its unfolding holds an occurrence, and every other call stays as written. So `match lower && n == 0` on `Parse.Follows … (() => start lower n) …`, with that test `start`'s `if` condition, gives arms that still say `Parse.Follows`, about the `if`'s branches (`examples/accept/match-partial-unfold.sw`, [partial-unfold.md](proposals/partial-unfold.md)). A definition is opened at most once on each path, and at most 64 calls in all; past that, or where the search below finds nothing, the search below decides (`examples/accept/partial-unfold-falls-back.sw`, `examples/goals/match-no-rescue-through-calls.sw`). The same goes for the transport along the equation, below. If the search below can't run because the goal or a hypothesis is too large once its calls are computed (`solved: (start.settle plan 1000 |> …) = Some answer`, AoC 2020 day 11), which would fail with `E-RESOURCE`, the result as written is used without those checks, with the warning `W-MATCH-UNCONFIRMED`: a copy inside a call is then left unrefined, and an arm that needs it fails with its own error (`examples/accept/as-written-unconfirmed.sw`, stage 4). A hypothesis too large unfolded is read as written for the search below too (SW-4091), so a `match` that refines one gives the same warning (`examples/accept/large-hypothesis-match.sw`).
- **Otherwise, the goal as it computes.** The expected type is searched in its computed form, every call as what it computes to. An occurrence is found by shape: the same term, ignoring source positions and binder names. No definition is unfolded to look for it and no metavariable is solved, so `Ord.compare y x` is not an occurrence of `Ord.compare x y`. (`a <= b` as a `Bool` is `Nat.leq a b`, so it is an occurrence of it; `a == b` on `Nat` is the test of `Nat.decEq a b`, which computes to `Nat.equal a b`, so it is an occurrence of that too.) This is how a `match` reaches a copy of the scrutinee inside a definition the goal mentions: with `isBig n` both shown and inside `label n`, both are replaced, and the branches' goals hold no calls. A closed scrutinee that computes to a constructor (`isBig 20`) has no occurrence in the computed goal, so the `match` replaces nothing, even where the goal as written shows `pick (isBig 20)`. Once the branch's pattern is put in, the goal computes further.
- **Hypotheses.** Variables in scope whose types mention the scrutinee (`h: Nat.leq a b = False -> …`), and the variables whose types mention those, are copied: in each branch they have the replaced type. Variables whose types don't mention it are left alone. A `let`-bound variable is copied like a parameter, as an opaque hypothesis: in the branches it has the replaced type, but its value is forgotten (it's no longer definitionally the value it was bound to; the value is passed in from outside, so nothing is lost for the code after the `match`). So after `let small := halfSmall n`, `match e: half n with …` lets a branch match on `small` at its refined type (`examples/accept/match-let-hypothesis.sw`).
- **The equation.** `match h: e with` adds `h: e = pattern`, about the original expression. It is the one thing in scope that still mentions `e`, so a refined hypothesis is used as it is (`rewrite h at found` finds nothing: `E-REWRITE-NOTHING` says the `match` replaced `e`). An unnamed `match` gets the same equation, hidden, when an arm needs it: if the arms fail and one of them met a proof whose type differs from what's expected in having `e` where the other has the pattern, the arms are checked again with the equation bound, and the two bullets below use it as they use `h`. An `[auto]` argument made in an arm gets it the same way: one whose proposition mentions `e` and that can't be proved without it has the arms checked again with the equation bound, so `make xs first` with `[auto h: xs.head = Some first]` checks in the `Some first` arm of `match xs.head with`, as in a `match h: xs.head with` (effectful-let-facts.md (c3)); one that needs an enclosing unnamed `match`'s equation too gets both (`examples/accept/match-auto-hidden-equation-both.sw`). `arithmetic`, `byComputing` and a record literal that leaves out a proof field, failing on a goal that mentions `e` as written, also have the arms checked again with the equation bound, whether or not `e` was in the goal or a hypothesis at the `match`. In a declaration, a `match` checked again against the same goal and hypotheses (inside an enclosing `match`'s second check, say) goes by what its first time learnt: it goes straight to the second check where that worked, and after a failed second check it is checked again that way only once every enclosing `match` whose equation that failure wanted has its equation in scope (`examples/accept/cases-match-hidden-equation-at-leaf.sw` has a `cases` whose leaves, with other goals, are checked afresh), so nested `match`es cost a number of checks at most quadratic in their depth. A `match` whose arms check the first time, and whose `[auto]` arguments need no equation, is unchanged, and if the second check fails too, the first one's error is the one reported ([match-refinement.md](proposals/match-refinement.md) R2). Examples: `examples/accept/match-refines-hypotheses.sw`, `examples/accept/match-auto-hidden-equation.sw`, `examples/reject/match-auto-hidden-equation-not-enough.sw`, `examples/accept/match-unnamed-transports-proofs.sw`, `examples/reject/rewrite-refined-by-match.sw`.
- **Terms written in the branch, rewritten along the equation.** A term written in the branch isn't refined: a lemma `widthOf slot` still says `slot.field` where the branch's goal has `None`, and so does `h` itself where a refined lemma's premise wants `None = None`. Where a proof's type differs from what's expected only in having `e` where the other has the pattern, either way round, it is rewritten along the equation, as `rewrite h at t then t` would (SW-1538). The proof's type is searched for `e` as the goal is, as written first: a subterm with `e`'s head is an occurrence if it equals `e` up to computation, so a lemma stated with `xs.map (y => f a y)` fits a `match found: xs.map (f a)`, and the motive keeps the type's calls; that result is used only if it replaces every occurrence the search over the computed type would, else that search's is (`examples/accept/match-equation-as-written.sw`, [goal-as-written.md](proposals/goal-as-written.md) stage 3). So the obvious helper lemma fits, named `match` or not. Proofs only; data isn't transported. Examples: `examples/accept/match-equation-transports-proofs.sw`, `examples/accept/match-refined-lemma.sw`, `examples/accept/match-lemma-hidden-equation.sw`, `examples/accept/match-written-argument-transported.sw`.
- **`byComputing` rewrites what it uncovers.** When `byComputing` can't prove a goal that still has `e` in it once computed (a premise written in the branch, `slot.field = None`; a copy brought in by a `rewrite`; or one that a definition shows only once the `match` has replaced another, as `kept (if False then None else Some n)` computes to `not (spare n)`), it rewrites every `e` the goal shows to the pattern, along the equation, and tries again. That can let the goal compute further and show another `e`; after 8 rounds it stops with `E-MATCH-ROUNDS`. Tried only after `byComputing` failed, so a proof that checked before keeps its term ([match-refinement.md](proposals/match-refinement.md) R3). Examples: `examples/accept/match-refines-uncovered-copy.sw`, `examples/accept/match-equation-refl-premise.sw`, `examples/accept/match-refines-goal-again.sw`, `examples/reject/match-refine-rounds.sw`.
- **`auto` arguments.** A scrutinee that is an application with an `auto` argument is searched as elaborated: `match e: Ord.compare x y with` replaces `Ord.compare x y` in the goal and in `h: Ord.compare x y = Less` without `[ord := ord]` (SW-188; an application's dictionary is found as soon as its arguments fix its type, before the goal is searched).
- **Not found (`W-MATCH-NOT-FOUND`).** If the expression is in neither the goal nor a hypothesis as they compute, the `match` refines nothing, so every arm starts from the goal unchanged. A named `match` warns when its arms fail or when none of the arms uses its equation `h`; an unnamed `match` warns only when its arms fail, since it is often a case split for the arms' own sake. The warning shows the expression it looked for and the goal, and the note says to write the expression as the goal shows it, `rewrite` the goal first, or bind it with a `let`. It is given only in a proof, at a proposition goal, and not while the goal holds an unknown (`examples/reject/match-not-found-arm-fails.sw`, `examples/reject/match-not-found-unnamed.sw`). A `match` on several expressions looks for all of them before deciding any, so one the program tests only after another came out one way (it is inside an arm of that first decision) isn't found; when another of the `match`'s expressions was found, a note says to nest the two, `match` on the first alone and on the second inside its arm, or to use `cases`; a missing case reported for such a `match` says it may be impossible and offers no arm to add (SW-7751, SW-7839, `examples/reject/match-two-decisions-at-once.sw`). So a `match` in a lambda passed to a lemma sees the goal only once the lemma's conclusion has been compared with it. That comparison comes before the arguments are checked where the conclusion mentions only arguments written `_` and variables: in `List.countCongMem xs _ _ (x _ => match … with …)` against `xs.count p = xs.count q`, the lambda is checked against `p x = q x`, not against two unknowns its first arm would make equal (SW-5220, `examples/accept/match-in-lambda-argument-knows-goal.sw`). Checking those variables first changes the order unknowns are solved in, so a definition's body that fails with it is checked once more without it, and the rule never rejects a body the ordinary order accepts (`examples/accept/variable-plan-retried-without.sw`). Where an argument is anything else, or nothing outside the lambda says what the predicate is (`let none := List.countNone xs _ (x m => match …)`, whose `let` has no type), write the predicate out or move the `match` into a lemma. There the lambda is checked against a goal holding an unknown (`?p x = False`), and an arm that fills it in chooses the predicate: `byComputing` in the first arm makes `?p x` be `False`, and the call proves something about `x => False`. If the `match` didn't find its expression, the goal held an unknown standing for a call's argument, applied to a variable of the lambda's that the expression uses (`x` in `?p x`), and an arm then filled it in, the `match` warns with this code, saying what the goal was and what the arm made the unknown be; the error, if any, comes later, where the call's result is used (SW-5233, `examples/reject/match-chooses-unknown-goal-argument.sw`, `match-chooses-unknown-goal-let.sw`).
- **A copy that came after.** In a named `match`, a goal whose definitions compute only once the `match` has replaced its scrutinee can still hold a copy of it (`kept (drop n)`, with `match isSpare: spare n`, computes to `(spare n).not` in the `False` arm). `byComputing` fails there, and the `E-REFL` says the equation is what knows the copy: "a side still holds the `match`'s scrutinee after computing … its equation `isSpare: spare n = False` says what it is in this branch, and `rewrite isSpare then …` uses it" (SW-3755, `examples/reject/refl-arm-names-match-equation.sw`).
- **Not inside a stuck call.** A `match e: t.note` replaces `t.note` only where the goal shows it, as written or computed. A call stuck on `t` (`Token.extra t`, whose body matches `note` out of `t`) hides it, so `byComputing` fails in the arms; the error says so (a note after "stuck on `t`"). Destructure with a record pattern (`match t with | Word _ note => match note with …`) or state a helper lemma with the part as a variable (`examples/reject/match-scrutinee-inside-stuck-call.sw`, SW-3678).

Nothing else changes. The definitions and lemmas you call keep their statements, so a lemma stated about the folded form (`accessible grid s r c`) fails with a type mismatch against a branch's goal that is a step further along. This was the main surprise in the day 4 proofs ([aoc-2025.md](aoc-2025.md), pain point 1), and it is predictable once known. To avoid it, give the lemma the matched value as an argument (`sweepRowCases` on the marks, `ifFloorRoll` on the condition), or state it about the computed form.

The same goes for an occurrence a lemma brings in. The `match` replaces the scrutinee everywhere in the goal it is given, inside lambdas too: with `step: ok x` the `True` branch of `anyR (ys => all2 ok (Cons x ys)) rest` is `anyR (ys => all2 ok ys) rest`, as `all2` computes to `ok x && …` and that to what follows. A `rewrite` with a lemma inside the branch puts the lemma's statement into the goal, and an `ok x` in it is still there. `byComputing`, closing the `rewrite`, rewrites it along the equation (the bullet above), inside a lambda too, as `ok x` doesn't mention the lambda's parameter. `cases` doesn't: there `rewrite step` replaces it by hand, and `E-CASES` says so when such an occurrence is inside a function (SW-882, `examples/accept/match-scrutinee-from-lemma-under-lambda.sw`).

This is how a proof splits on an `if`: matching on the condition replaces it in the goal, and `h` is the evidence for the branch. No motive is written by hand (`Bool.inspect` asks for one).

```
theorem pickGe: (w: Nat) -> (xs: List Nat) -> (c: Nat) -> (after: List Nat) -> c <= Pair.fst (Bank.best.pick w xs c after)
  | Succ w, [x, ..more], c, after =>
    match e: Nat.leq (Succ c) x with
      | True  => Nat.leTrans c x (Pair.fst (Bank.best.pick w more x more)) (Nat.lessLe c x e) (pickGe w more x more)
      | False => pickGe w more c after
```

The condition may be written `a <= b` or `Nat.leq a b`: they are the same `Bool` (`match h: a <= b with` was `E-MATCH-MOTIVE` before SW-206, since a proposition is not a `Bool` to match on; it is now read as the `Bool` it decides). On any other type whose decision computes to `Bool.decTrue b`, `match h: c < x with` matches on `b`, the comparison an unfolded `if c < x` holds: on a `Fin`, ordered by `Ord.byKey Fin.toNat`, that is `Nat.leq (Succ (Fin.toNat c)) (Fin.toNat x)`, so the branches see the `if` decided and `arithmetic` reads `h` (D1073, `examples/accept/match-decided-by-key.sw`). A test of literals alone computes (`3 ≤ 5` is `True`), and `h` would be `True = True`; where the body doesn't check with that, it is checked once more with `h: 3 ≤ 5` in the `True` branch, as under `if h: 3 ≤ 5`, so `f h` finds the `k` of `f: 3 ≤ k → …` (`examples/accept/named-match-literals.sw`). The `False` branch's `h` stays the computed equation: for `¬(3 ≤ 5)`, write `if h:`. Hypotheses whose types mention the condition (`h: Nat.leq a b = False -> …`) are generalised too, and a branch's goal has already computed one step further, so a branch may need less than the same proof under `Bool.inspect` did. Real proofs: `aoc/src/Aoc/Year2025/Day03/Proofs/Best.sw` (`pickGe`, `pickLen`, `pickSub`, `pickBestStep`) and `aoc/src/Aoc/Year2025/Day02/Proofs/Repeated.sw` (`window`).

A `match` on a *decision* (`match Nat.decLessEq 10 value with | { holds = True, sound = big, complete = _ } => … | { holds = False, … } => …`) replaces the decision, which computes to the record `{ holds = Nat.leq 10 value, … }`, wherever that occurs, and refines an `if` on it too: every `if` on a decided proposition holds its decision, whether its branches use the proof or not (a plain `if` and an `if h:` are the same term, docs/proposals/decidable-record.md §3.1). Use it for the evidence in its `sound` and `complete` fields; to split on the `if` alone, matching on the condition, `match h: 10 <= value with | True => … | False => …`, does the same with less to write (`examples/accept/match-decision-refines-if.sw`, 2021 day 18's `split`, SW-1719, SW-2751).

**Proving things about a definition with an inner `match`.** A `match` inside an arm that isn't the whole right-hand side (an operand of `||`, say) becomes a generated function whose name source can't write, so a lemma can't mention it. A proof doesn't need to:

- *Arms compute.* A call with constructors where the definition splits is already its right-hand side, so `reach (Cons line rest) c (Succ k) d` is an `if` on `charAt line c == '^'` without any lemma, and any equation of that kind is `byComputing`.
- *Match on the condition.* `match e: cond with` refines a hypothesis about the call (a parameter, a lambda's variable or a `let`), because the condition is there once the call has unfolded.
- *Leave the inner `match`'s part as `_`.* Arguments you write out inside a branch (`reach (Cons line rest) c (Succ k) d`) are elaborated afresh and aren't refined, only the goal and the variables in scope are. A `_` is solved by unification from the hypothesis, so the generated function is filled in and never written. The type mismatch note for a written-out argument suggests this.
- *Split its scrutinee to make it compute.* The generated function unfolds once its own scrutinee is a constructor, so `match c with | Zero => … | Succ b => …` turns the hidden operand into `False` or `reach rest b k d`.
- *To state something about it, write it again.* The same `match` written in a lemma, with the same patterns and results, capturing the same variables in the same order, is the generated function the definition calls, not a second one, so the two sides are one function to `byComputing`, `rewrite` and `match c:` alike, even when it calls the definition it's written in, as `reach`'s does (SW-5213, `examples/accept/match-repeated-in-statement.sw`). That holds when the definition is one the lemma names (or whose body those name), and not when the lemma or the definition has an `unfolding` clause. A copy that captures more is another function: a `let` or parameter in scope before it that the original didn't see is captured too, so write the copy before such a `let`, or in a lemma of its own. Inside a proof's body, a copy is recognised once the checker needs it to be (after a first try at the body failed without it); one whose arms check without it keeps `W-MATCH-NOT-FOUND`. A `match` that differs in anything (an arm, a variable's type) is a different function; two such are compared by their bodies, but not when one calls the definition it's written in (SW-386, D1091). To refer to it by name instead, make the `match` a local `def` in the arm and refer to it from outside as `owner.name` ([Local definitions](#local-definitions)).

Example: `examples/accept/match-inner-match-proof.sw`; a real proof is `fallKeeps` in `aoc/src/Aoc/Year2025/Day07/Proofs/Part1.sw`. Design: [proposals/equation-lemmas.md](proposals/equation-lemmas.md).

A scrutinee that performs abilities runs once, in order from left to right, before any branch is chosen, and `match h: e` then gives `h` about its result, a variable. A scrutinee that performs nothing once its callbacks are known to be pure (`xs.find p` with a pure `p`, though `List.find` may perform whatever `p` does) is matched as written, as in a pure definition, so `h: xs.find p = None` can fill a proof field in a `{Fail}` definition (SW-6871, `examples/accept/match-equation-performs-nothing.sw`). Branches may perform abilities too, if the ability row of the definition allows them.

The first version has limits. Each one is `E-MATCH-MOTIVE`, and the message says how to get round it:

- the same variable is matched twice (`match n, n with …`);
- one scrutinee is part of another (`match n, Succ n with …`);
- the type of one expression scrutinee mentions another expression scrutinee;
  (not a hypothesis that is only carried along: a `let`-bound name, as `rewrite … at h then` rebinds `h`, whose pattern in every alternative is `_` or its own name tests nothing, so the `match` is checked without it, and the name has its refined type in each alternative as every hypothesis in scope does: `examples/accept/match-carries-rewritten-hypothesis.sw`)
- generalising a scrutinee makes the type of something else ill-formed.

The way round all of them is a top-level helper with a written signature.

An `if ok: p` whose branch uses `ok` is not one of them, in a proof: `match e: p with` (and `cases`) puts `True` or `False` for the test and leaves the branch its proof of `p`, and a hypothesis that is a proof stays in the goal as it was, beside its refined copy in the arm (`examples/accept/rewrite-if-branch-uses-proof.sw`).

A proof written in the goal is not one of them either. In `Some ((f n).get (h n)) = f n`, with `h: ∀ (k: Nat) => f k ≠ None`, `match returned: f n` replaces `f n` in the goal, where `h n` would still prove `f n ≠ None` while `Option.get` now wants a proof about the pattern. When the goal can't be generalised the usual way, the `match` takes such a proof out as a hidden variable of the type its place now wants (`x ≠ None`), as it copies a variable in scope (above), and passes the proof written; in the arms that variable's type is refined like any copy's (`Some v ≠ None`), so the `Some` arm computes. Any two proofs of one proposition are the same to the kernel, so nothing an arm proves changes (docs/proposals/match-generalise-proofs.md). The proofs taken out are the arguments of a definition at a proof parameter (one whose type is a proposition) whose earlier arguments the `match` generalises, in the goal and in the types of the variables it copies (`(big: (f n).get (h n) > 3)`); one under the goal's `∀`s that mentions their variables is taken out closed over them (`p: ∀ (k: Nat) => …`, used as `p k`). Data is never taken out: in `two (List.length [1, 1]) Two b = 2`, with `Two: Tagged 2`, generalising the length leaves `Two` where a `Tagged s` is wanted, and the arms would have to prove the goal for every `Tagged s`, not for `Two`; that is still `E-MATCH-MOTIVE`, and the message names the argument (`` `Two`, an argument of `two`, has type `Tagged 2`, which the generalisation changes, but it is data, not a proof ``). A proof that mentions a variable bound in the goal by a function, a `let` or a `match` can't be taken out either, and the message says so. A guard in a proof's `match` (`| n if p n =>`) takes such proofs out too, when its arms don't check unrefined. A `byComputing` says nothing of what it proves, so when one taken out stands for every `byComputing` in the goal and the motive is still ill-formed, each is taken out by its place instead (the call and the arguments before it): a named `match` in a program, or a plain `if`'s retry as one, passes its helper `byComputing` for `test = test`, which a proof's `match` on that test turns into `test = s`, beside an outer `if k != 0`'s `byComputing` that proves something else (SW-7011, `examples/accept/match-generalise-named-match-equation.sw`). Examples: `examples/accept/match-motive-proof-term.sw`, `examples/accept/match-generalise-proof-astar.sw`, `examples/accept/guard-refinement-proof-taken.sw`, `examples/reject/match-motive-data-term.sw`.

JavaScript: a `match` that is part of the case tree, with a tail call to its own definition in a branch, becomes a loop like any self tail call. A generated definition doesn't: a `match` that is lifted, in tail position, whose branch calls the owner, is a pair of mutual tail calls, and those aren't loops yet. Deep recursion through it can hit the JS stack limit, which is reported as the boundary's out-of-resources error. A tail `match` on a parameter (the whole right-hand side) isn't affected. Examples: `examples/accept/match.sw`, `examples/extract/match.sw`. Design: [syntax-conveniences.md](proposals/syntax-conveniences.md) section 4.

#### Guards: `| p if c => e`

An arm may end its patterns with `if` and a condition: the arm applies only when the patterns match and the condition holds. When it doesn't, the arms below it are tried, as if the arm were not there:

```
def clamp (limit: Nat): Nat → Nat
  | n if n <= limit => n
  | _ => limit

def firstBig (xs: List Nat): List Nat :=
  xs.filterMap (match some | x if x > 2 => x * 10)
```

A guard works in every kind of `match`: `match … with`, a definition's arms, and the clause lambdas `match |`, `match some |` and `matches |` (in `matches`, an arm with a guard and no `=>` is `True`). It covers the whole arm: with several patterns (`| a, b if a < b =>`) it comes once, after the last, and with an or-pattern (`| 'a' | 'e' if strict =>`) it is tested for whichever alternative matched. It stops at the `=>` outside brackets, so `| x if flag => e` is a guard and a result, not a lambda. `if h: P` names the fact in the arm, as in an `if` expression. An arm with `()` and no result can't have a guard (`E-PARSE`), nor can a handler clause, `match induct`, `match reify`, a pattern `let` or a lambda's pattern.

- **What the arm knows.** The arm is the `then` of an `if` on the condition and the arms below it are its `else`, so they know what an `if` would tell them. A decided proposition (`n != 0`, `x < y`) is an anonymous hypothesis in the arm, that `auto` finds (`| (i, xs) if i < xs.length => xs.getLt i` checks the `getLt`), and its negation is known below. A plain `Bool` condition (`here == wanted`) tells nothing.
- **In a proof, a guard refines the goal** (D3701, docs/proposals/guard-refinement.md). Where the arm proves something, `| p if c => a | rest` refines like `| p => match g: c with | True => a | False => rest` when it can, and otherwise splits as before: the condition is replaced by `True` in the arm and by `False` in the arms below, in the goal and in the hypotheses, so `clamp limit n` computes in each arm and a proof can follow a guarded program arm for arm (`examples/accept/guard-refinement.sw`). As with `match g: c`, the hypotheses whose types mention the condition are copied, and the names the arms give them, in the guarded arm and below, mean the copies (`examples/accept/guard-refinement-copies.sw`); the arms below don't see the names the guarded arm bound (`…-hidden-names.sw`). Where refining that way fails and the condition is a `Bool` variable (`| 0 if flag => …`; one the arms below match on has already been split before the guard, so the condition is `True` or `False` there), the variable is split where it is instead, as `match flag` splits it, so `flag` is `True` in the arm and `False` below wherever it is written, `same (pick flag) v` included, and the fact reads `True = True` (`…-variable.sw`, where `onlyInPlace` checks no other way). The facts keep the equations' forms (D3699): a `Bool` condition `c` gives `c = True` in the arm and `c = False` below, a decided proposition `P` gives `P` and `¬P`, and `a && b` stays one `Bool`. A `rewrite`, of the goal or `at h`, the refinement leaves with nothing to find, by the guard's fact or by an equation that has the condition (`rewrite clamp.eq1 limit n g`), is skipped with `L-REWRITE-UNNEEDED`, whose quick fix drops it, if the proof checks without it (otherwise the refined arm fails, with `E-REWRITE-NOTHING`, and the guard falls back as below; `examples/accept/guard-refinement-rewrite.sw`, `…-rewrite-at.sw`). Where the goal can't be generalised (no well-typed motive, or the condition waits on an unknown), or where an arm fails once refined but checks unrefined, the guard splits without refining, as an `if` in a proof does, so no proof that checked before refinement stops checking (D3688). If both fail, the errors are the refined split's. A program's guard is unchanged.
- **Coverage.** An arm with a guard covers nothing: the checker doesn't reason about conditions, so `| n if n < 5 => … | n if n >= 5 => …` is `E-NONEXHAUSTIVE`, and the error points at the guarded arms and says to add an arm without `if`. A `match some` or `matches` is complete anyway, as its last hidden arm takes what no arm accepts, so `W-MATCH-TOTAL` doesn't fire when a guard makes it useful. `W-REDUNDANT` knows a guarded arm isn't a covering one: an unguarded arm after a guarded one that looks the same is reached.
- **Abilities.** A condition can't perform operations (`E-ABILITY`): it runs inside the case tree, where nothing can be sequenced. A pure call, even of a function whose abilities come from its callback (`xs.all (y => y > 2)`), is fine; for an operation, run it first with `let`.
- **Size.** A guard keeps the arms below it where a plain arm would end the search, so guarded arms that match different columns copy them: a `match` may make 4096 such copies (`E-MATCH-SIZE`): many guarded arms over many plain ones are fine, but each further guarded arm on another column doubles the count. Move some of the arms into a helper.
- **Order.** The splits that arms below a guarded arm need are made before the condition is tested, so a guard may wait for another column to be taken apart. Nothing observable changes, as conditions are pure.
- **Equations.** A guarded arm's generated equation takes its condition as its last hypothesis, `guard` (`h` for `if h: P`), in the form it is written (D3699): a condition written as a `Bool` `c` (a comparison, `xs == []`, `a && b`, any other `Bool`) gives `c = True` (`clamp.eq1: (limit n: Nat) → (n <= limit) = True → clamp limit n = n`, shown `n ≤ limit`), and one written as a proposition (`n != 3`, which is `n ≠ 3`; `xs = []`; `if h: P`) gives the proposition (`skipThree.eq1` takes `n ≠ 3`); an `if h: P` whose `P` is a `Bool` test `b = True` fails as `b = False`, as a `Bool` does. `&&` isn't split: a proof that wants the conjunction writes `guard.read` (`(a && b) = True` reads as `a ∧ b`), or `guard.left`. So is a conjunction of decided sides whose proof the arm uses, `if i < n && 0 < i => xs.getLt i`, which the definition tests by `Decidable.elim` on `i < n ∧ 0 < i`: it is stated `(i < n && 0 < i) = True` and `… = False` (SW-4344). An arm below it takes `notArmJ`, that the condition failed, in the same form whichever `if` the definition tests it by: `c = False` for a `Bool` (`clamp.eq2: (limit n: Nat) → (n <= limit) = False → clamp limit n = limit`), and for a proposition `¬P`, except that `¬(n ≠ 3)` is said `n = 3`. Where the earlier arm's patterns take only some of its values, the hypothesis is Lean's form, `∀ vars => x = p → … → c = False` for a `Bool` and `… → P → Void` for a proposition. A guard adds no name: equations are numbered by arm as before. `f.induct` gives each case the same facts. An equation isn't generated (`E-NO-EQUATION`, with the reason) where the right side computes on a condition's proof that isn't known to be the only one (D2180; an arm that only passes the proof on where nothing computes on it gets its equation, SW-1429), or where the proof needs a split on an indexed family; prove such a case by hand with `f.unfold` or by matching on the condition (docs/proposals/pattern-guards.md §6, `examples/accept/pattern-guard-equations.sw`).

Examples: `examples/accept/pattern-guards.sw`, `pattern-guard-facts.sw`, `pattern-guard-proofs.sw`, `pattern-guard-effects.sw`, `pattern-guard-redundant.sw`; `examples/reject/pattern-guard-*.sw`. Design: [proposals/pattern-guards.md](proposals/pattern-guards.md).

##### A repeated name

A name written more than once in one arm's patterns matches only when the parts are equal. The first occurrence binds the name; each later one is a hidden variable, and the arm gets the condition "equal to the first", decided by the type's `DecEq` (the proposition `=`, not `==`), before any condition written after `if`, joined with `&&`. So `| Exactly c, Exactly c => Exactly c` is the arm `| Exactly c, Exactly c2 if c = c2 => Exactly c`, the same term with the same hash, and everything above holds for it: it covers nothing, and a proof sees `c = c✝` in the arm and `c ≠ c✝` below it. Each later occurrence is compared with the first, left to right and depth first: `| (a, a, a)` is `| (a, b, c) if a = b ∧ a = c`, and `| (a, a) if 0 < a` is `| (a, b) if a = b && 0 < a`, so the user's condition may assume the equation. A name bound in an or-pattern counts once, so `| (Left a | Right a), Some a` compares what either side holds with the option's.

- **Where.** Match arms, a definition's arms, the clause lambdas `match |`, `match some |` and `matches |`, and a comprehension's `some p in xs` generator. A name from outside the arm (a definition's parameter, an enclosing `let`, lambda or `match`) isn't compared: the arm's name hides it, with the hint `L-SHADOW` (D3947); compare with it in a condition, `| [y, ..rest] if y = x`.
- **Where it is an error,** `E-PATTERN-REPEAT`: where a pattern can't fail (a `let`, a lambda's parameters or pattern, a `for` generator without `some`, a `match induct` case's binders; D3948); and, for now, an arm whose condition is named (`if h: c`: write the equation into the named condition), an absurd arm (`| p, ()`, which has no body to test), and a repeat inside one alternative of an or-pattern (`| Some ((a, a) | (a, _))`).
- **Recursion.** The body's name is the first occurrence, so a value rebuilt from it is equal to a part of what was matched but isn't that part: `| [a, a, ..rest] => dedupe [a, ..rest]` is `E-TERMINATION`, as `[a, ..rest]` isn't the tail. Write the condition and recurse on the later occurrence, `| [a, b, ..rest] if a = b => dedupe [b, ..rest]` (SW-5929).
- **No `DecEq`.** At a type without one (a function type, or a type variable with no `[auto decEq: DecEq a]`) it is `E-INSTANCE-NONE`, worded about the repeat: "`f` is written twice in this arm, which compares the two, but `Nat → Nat` has no `DecEq`".
- **Display.** The hidden variable is shown as the name with a dagger, `c✝` (numbered `c✝¹` when several are alike), in goals and in the arm's equation (`merge.eq2: (c c✝: Color) → (guard: c = c✝) → …`); go to definition and rename on a later occurrence reach the first.
- **Cost.** The comparison is the type's: `| t, t` on two trees compares them whole.

Examples: `examples/accept/pattern-repeat-{merge,three,guard,induct}.sw`, `examples/goals/pattern-repeat.sw`, `examples/reject/pattern-repeat-*.sw`. Design: docs/proposals/equality-patterns.md.

#### Missing cases

When the alternatives of a `match`, or the arms of a definition, leave out some constructors, `E-NONEXHAUSTIVE` lists every case that is missing, as arms to paste, one per line, each ending in `?` so that it checks as an open goal (SW-1027):

```
[E-NONEXHAUSTIVE] Error: missing cases: no arm matches 2 patterns
| Square _ => ?
| Tri _ _ => ?
```

A missing case is the whole row of patterns, one for each scrutinee or argument, separated by commas, so a `match` on `(Option a, Bool)` with two arms can be told `| (None, False) => ?` and `| (Some _, True) => ?`. A field the arm doesn't need is `_`, and implicit fields aren't written. A list is `[]`, `[_, .._]` (`Cons _ _`) and so on, as a list pattern is written, and a pair `(a, b)`. On an indexed family a constructor that can't be there (`VCons` in a `Vec a 0`) isn't listed, as it isn't an error. At most 20 cases are listed, then `and N more`; add those and check again to see the rest. Where what's missing is numbers or characters (`Nat`, `Int`, `Char`, `Fin`), the message says which and names the smallest one missing (`numbers other than 0 and 1, such as 2`; for characters, the first from `'a'` up), and the fix is an arm with a variable or `_`. Beside a constructor a column leaves out, they are listed with it as arms with `_` for the gap (`| Red, _ => ?`), so neither hides the other. When the numbers or texts are one of several columns, or inside a constructor, the message adds the case they are missing in, with the column itself as `_` (`texts other than "a", in the case `True, _``). In `check --index`, the diagnostic has a `missing` member with the same cases (docs/proposals/code-navigation.md).

**Fixes.** The fixes the compiler knows are data (SW-3550, D3646): an import for an unknown name, the missing arms, the two `∀` style rewrites, and a likely field name for a misspelt one. `check` prints a `try:` line after a diagnostic for each fix that can be applied as it stands (`try: add `import Std (Map)``), and `check --index` gives each diagnostic a `fixes` list of `{title, applicability, edits}` (`certain` or `check`), the same edits the language server's quick fixes make (docs/proposals/code-navigation.md).

#### Impossible cases

A case can be left out when it can't happen: when, in that case, some variable in scope has a type with no values. That is an equation of two different constructors once the case is known and the types compute (`h: beats Rock theirs` is `False = True` when `theirs` is `Rock` or `Paper`), or a data type with no constructors (`Void`), including a type that computes to one (with `IsSome: Option Nat -> Prop` defined as `Void` at `None`, `h: IsSome o` once `o` is `None`), as well as the indexed families above. Numbers count as their constructors, `0` as `Zero` and `n + 1` as `Succ n`: with `h: xs.length = n` (or `n = xs.length`), the cases `Zero, [_, .._]` and `Succ _, []` of `match n, xs` are left out, since `h` computes to `Succ (List.length rest) = 0` and `0 = Succ (List.length rest)` there, whichever scrutinee comes first (`examples/accept/impossible-cases-numbers.sw`, SW-5506), and an arm written for such a case warns `W-UNREACHABLE` (SW-5512). Under an arm with a condition, the case left when the condition fails is filled in the same way. The checker fills in the arm `()` would be, the same term, so

```
theorem rockBeatsOnlyScissors ∀ (theirs: Move) (h: beats Rock theirs): theirs = Scissors :=
  match theirs with
    | Scissors => byComputing
```

checks, and so does the same left out of arms (`| Scissors, _ => byComputing` alone), in a theorem or a `def` alike (D3534). The variable needn't be a scrutinee: a hypothesis whose type mentions one is refined with it, and an indexed family's hypothesis is tried whatever it mentions (`i: Fin n` once a `Vec a n` is `VNil`, so `def first (v: Vec a n) (i: Fin n): a := match v with | VCons x _ => x` checks). An arm with a body for such a case warns, `W-UNREACHABLE` "this case can't happen" (D3535): `| Rock => (Bool.falseNotTrue h).impossible` above, with the label "here `h` is `False = True`, which can't hold" (or "is a `Void`, which has no values", or an indexed family's type, "which has no constructor that fits") and the note that the arm can be deleted. The editor shows the arm faded. It warns only when every case the arm covers is ruled out, not on a `()` arm, not on an arm with a condition, and not when the arm binds the impossible value itself (`| p => (Bool.falseNotTrue p).impossible` on a `p: False = True`, which is how a proof uses it), nor when a later arm would take the case once it's gone (`| Rock => … | _ => byComputing`: without the `Rock` arm, `_` would cover `Rock`, where `byComputing` fails) unless that arm warns too, nor on the last arm of a `match` whose arms are all ruled out (a `match` needs an arm; or write `()` there), nor on the cases `cases` makes, nor in a `match` refined as written (`W-MATCH-UNCONFIRMED`), where the proof the checker would fill in can be too large to check. On an alternative of an or-pattern (`| Paper | Scissors => …`, `Paper` ruled out), the note says that alternative can be deleted. The promise holds for all the warnings of a `match` at once: the checker compiles the `match` again as it would be without every arm and alternative it warns about, and warns only if each case they covered is then one it fills in (SW-3008). Of `| [], [] => …` and `| [], [y, ..ys] => …`, where either can go but not both (that leaves `[], _`, where a hypothesis matching on both lists doesn't compute), only the second warns, the arms chosen from the last up. A clause of a `match reify` never warns: each is required. An arm whose `match` is checked once for each case of an outer split (`| z, [x, ..rest] => match c: z with …` after a `match z, xs`) warns only if every check of it rules it out, so what is offered is never an arm another case needs. The arm is checked as ever and the term is the same (`examples/accept/unreachable-arm-hypothesis.sw`). A case that can happen is still `E-NONEXHAUSTIVE`, and the error lists only those (`examples/accept/impossible-cases-left-out.sw`, `examples/accept/impossible-case-indexed-hypothesis.sw`, `examples/reject/impossible-cases-one-possible.sw`). The same holds for the numbers a `match` on a `Nat` or a character has no arm for (`| 0 => … | 1 => …` with nothing for the rest): that case is left out as any other when a hypothesis rules it out, one that computes once `n` is known to be neither 0 nor 1 (`h: isSmall n = True` with `isSmall` defined by those numbers and `_ => False`, or `found: command key = Some n` on characters), and otherwise it is `E-NONEXHAUSTIVE`, "no arm matches numbers other than …" (SW-2990). A `match` on an `Int` or a `Fin` names its missing numbers as soon as it finds them, without looking for a hypothesis that rules them out (SW-3012). The checker doesn't search: the equation must be there, in the context, and compute to different constructors; a fact it would have to prove (`n < 0` with `n` unknown, or `h: n < 2` for the numbers other than 0 and 1) needs an arm. The filled-in proof of an equation of two `Bool`s or two `Ordering`s is the library's lemma (`Bool.falseNotTrue h`, `Ordering.lessNotEqual h`), the term the arm would be if written; for any other type it uses a function by cases on that type, a helper declaration of its own (`f.%match1`).

#### Clause lambdas: `match |`, `match some |` and `matches |`

A lambda whose body is a `match` on its parameters can be written as the alternatives alone, with no `match … with` and no parameter names. Three spellings; each is a lambda over an ordinary `match`, so the checker and proofs see nothing new (`docs/proposals/partial-lambdas.md`):

```
operators.any (match
  | Add => last <= target
  | Multiply => last * 2 <= target)          -- x => match x with | Add => … | Multiply => …

lines.filterMap (match some | Corrupted illegal => illegal)
                                             -- x => match x with | Corrupted illegal => Some illegal | _ => None

xs.filter (matches | [_, 'x', .._])          -- x => match x with | [_, 'x', .._] => True | _ => False
```

- **`match | p => e | …`** is total, and checked like any `match` (`E-NONEXHAUSTIVE` for a missing case). Several patterns in an alternative (`| acc, Do => …`) make a lambda of several parameters, and every alternative has as many patterns as the first (`E-PARSE` otherwise). Piped into, `e |> match | Some n => … | None => …`, it reads its alternatives before `e`'s type is known, so they may be what says it, in a definition with abilities too (`examples/accept/match-arms-first-performs.sw`; there it still waits where the unknown was in scope before the pipe, as in `let found := read text` and then `found |> match …`: SW-7894, `examples/reject/match-arms-first-waits.sw`); `match e with` waits for that type first, and where only its alternatives would have settled it (`match Json.decodeText body with | Ok request => price request`) the `E-UNSOLVED` on `e` has a note saying so (SW-7694; `examples/accept/match-arms-first.sw`, `examples/reject/match-arms-would-say-type.sw`).
- **`match some | p => e | …`** keeps what matches. Each result is wrapped in `Some`, and a last alternative `_ => None` is added, so it is an `a → Option b`, for `List.filterMap` (Scala's `collect`), `List.findMap` (`collectFirst`), `Option.flatMap`, `Map.filterMap` and any function of your own. The word `some` is the mark that values can be dropped; a plain `match` never drops a case. Where the type expected is not an `Option`, the error says that `match some` makes one. An alternative whose result is already an `Option` makes an `Option (Option …)`: write a `match` there. If the alternatives you wrote match every value, the added one is never used, and `W-MATCH-TOTAL` says to write `match` (and `map`); for `xs.filterMap (match some | …)` the editor's fix writes `xs.map (match | …)`.
- **`matches | p => c | …`** gives a `Bool`: the result of the alternative that matches, and `False` for the values none matches. An alternative may leave out `=> c`, which then means `True`: `matches | 133 | 160 | 5760`. Each result is checked as a `Bool` even where nothing else says what the form gives (`found |> matches | [] => limit != 7`), so a comparison is the `Bool` test, not a proposition. `W-MATCH-TOTAL` warns when the alternatives cover every value.

`some` is a keyword only between `match` and `|`, and `matches` only in front of a `|` that starts an alternative: `match some with …` still matches on a variable called `some`, and `matches + 1` uses a variable called `matches`. Because the form is an expression, a value can be fed to it with a pipe, `Key.next [27] |> matches | Incomplete` and `scan |> match some | Corrupted c => c`, and as an argument it needs brackets like any lambda.

As a definition's whole body the form is the written arms. `def f: A → Option B := match some | p => e` is `def f: A → Option B | p => Some e | _ => None`, with the same generated equations (`f.eq1`, …) and case tree; `:= matches | p` and `:= match | …` likewise, so a lookup table can drop its `Some`s and its last line:

```
def operationOf: Nat → Option Operation := match some
  | 0 => Sum
  | 1 => Product
  | 7 => EqualTo
```

The rules of `|` are those of `match … with`. On one line a `|` before `=>` continues an or-pattern (`matches | A | B` is true for both), and one after a result starts the next alternative, so alternatives with different results go on their own lines, lined up. An inner `match` on one line takes the alternatives after it: bracket it, or use lines (`examples/reject/clause-lambda-nested-one-line.sw`). Guards (`| p if c => e`) work here as in any `match` (see "Guards" above).

**The parameter has no written type.** Where nothing fixes it as the form is checked — a `let` with no result type, say — the `match` is checked before the parameter's type is known, and a number pattern can fail there with `E-TYPE-MISMATCH`, "these patterns match a `Nat`, but the argument's type isn't known here" (`examples/reject/number-patterns-type-fixed-by-pattern.sw`). That includes a number nested in a tuple pattern inside `Some`, as in `let ok := match | Some (0, b) => b = 3 | None => 0 = 0`: a tuple pattern alone is fine, since its constructor fixes the type, but the `0` has none to be read at. Write the lambda with its parameter: `let ok := (p: Option (Nat, Nat)) => match p with | Some (0, b) => b = 3 | None => 0 = 0`.

**In a proof**, write the program's lambda again. A clause lambda becomes a generated function, and the same lambda written elsewhere (the same alternatives, over variables of the same types) is that same function, not a second one: so a proof about `def firstBig (xs: List (Nat, Nat)) := xs.find (match | (a, b) => a < b) |> .map .fst` can say `match c: xs.find (match | (a, b) => a < b) with …`, and the search finds the program's call in a hypothesis about `firstBig xs`. This holds for the lambdas of the definitions the theorem refers to (in its statement or body), and for the same lambda written twice in one body; not for a lambda in another theorem's proof, which stays private to it. The copy must capture the same variables in the same order: a `let` in scope before it that the program's lambda didn't see makes it another function (move the `match c:` before the `let`). The search sees the copy as the program's only after a first try at the body fails without it, so a `match c:` whose arms all check unrefined keeps its `W-MATCH-NOT-FOUND` and the goal unchanged. A lambda that differs in anything is a different function, compared with the program's by computing, as before (`examples/accept/clause-lambda-in-proof.sw`, `clause-lambda-in-proof-literal.sw`; design: [proposals/clause-lambdas-in-proofs.md](proposals/clause-lambdas-in-proofs.md)).

Examples: `examples/accept/clause-lambda.sw`, `match-some.sw`, `matches.sw`, `matches-bool-comparison.sw`, `match-some-covers-every-value.sw`; `examples/reject/match-some-not-option.sw`, `matches-not-bool.sw`, `clause-lambda-arity.sw`. The lemma for proofs about `filterMap` is `List.memFilterMap`.

### `calc`

`calc` writes a proof as a chain of steps, one per line. Each step is `_ R e`, where `R` is `=`, `<=`, `<`, `>=`, `>` or `<->` (`↔`), followed by `:= proof`:

```
theorem mixed ∀ (a: Nat) (b: Nat) (h1: a = b) (h2: b <= 3): a < 5 :=
  calc a
    _ = b := h1
    _ <= 3 := h2
    _ < 5
```

The steps line up, one column further right than the line `calc` is on, and each starts with `_` (so inside a `calc`, a line starting with `_` is the next step, not an argument of the line before). `calc` is a keyword; the relation always goes on a step line, so `calc a = b := p` is a syntax error. `calc` is an expression, usable wherever a proof is.

- **Steps.** `e0` is inferred, and each later expression is checked at its type. Step `i` is the proposition `e(i-1) R e(i)`, and its proof is checked against that. A proof that proves something else is `E-CALC-STEP`, pointing at the proof and saying what the line says.
- **A step with no proof** is closed by `byComputing`, checked against the step's proposition: the step holds if that proposition computes to true. For `=` that means the two sides compute to the same value. For `<=` and `<` it is about the order proposition, not the ends: `_ <= n` after `0` needs no proof (`Nat.leq 0 n` computes to `True`), but `calc n` then `_ < n` is rejected even though both ends are `n`. For `↔` it is about the ends: the step holds if its two propositions compute to the same one, and is `Iff.refl`. Otherwise it is `E-CALC-STEP` ("this step has no proof, and `byComputing` doesn't prove it").
- **Relations.** `=` works at any type. `<=` and `<` are on `Nat` only for now (`E-CALC-RELATION`), and `=`, `<=`, `<` can be mixed freely. `>=` and `>` chain the other way round: a chain whose steps are `=`, `>=` and `>` is read from its last expression back, so `calc a` / `_ > b := p` / `_ >= c := q` is `calc c` / `_ <= b := q` / `_ < a := p` and proves `c < a` (which is what `a > c` means); the proofs are those of the flipped steps (`p: b < a`), and an `=` step's proof is used flipped, with `Eq.flipped`. `<`/`<=` and `>`/`>=` can't be mixed in one chain (`E-CALC-RELATION`). `↔` steps are between propositions (`E-CALC-RELATION` on any other type), and mix with `=` steps as orders do: an `=` between propositions next to a `↔` gives `↔` (SW-6121). `↔` with an order (`<`, `<=`, `>`, `>=`) in one chain is `E-CALC-RELATION`, naming a step of each: one chain is about propositions or about numbers, never both. A chain of `=` steps between propositions stays an `=` chain, never read as `↔`. Every expression of a `calc` is written above comparisons, so a proposition with a comparison in it is bracketed: `calc (x ∈ xs)` / `_ ↔ (x ∈ ys) := h`. Other relations (`!=`, …) aren't chained; `!=` is a syntax error.
- **The conclusion.** The chain proves `e0 R e(n)`, where `R` comes from folding the steps' relations left to right: `=` with `R` is `R`, `<=` with `<=` is `<=`, any `<` makes it `<`, and `↔` with `↔` is `↔`. The steps are joined with the proofs people write by hand: `Eq.trans`, `J` with `Eq.flipped` for `=` next to an order or `↔`, `Nat.leTrans`, `Nat.lessTrans` and `Iff.trans`, and the kernel re-checks the result as usual.
- **With a goal.** Where the type is known, the chain is checked against it by computation: its first and last expressions only have to compute to the goal's sides, and its relation must be the goal's or compute to it — for example, a `<` chain ending at `Succ b` proves `a <= b`, since `a < Succ b` computes to `a <= b`; `<` is not otherwise weakened to `<=` (`Nat.lessLe` does that). Otherwise it is `E-CALC-GOAL`, naming the end that differs. With no goal (`let h := calc …`), the chain has the type `e0 R e(n)`.

| steps so far, next step | result | term |
|---|---|---|
| `=`, `=` | `=` | `Eq.trans p q` |
| `=`, `R` | `R` | `J (w _ => w R c) q p.flipped` |
| `R`, `=` | `R` | `J (w _ => a R w) p q` |
| `<=`, `<=` | `<=` | `Nat.leTrans a b c p q` |
| `<`, `<=` | `<` | `Nat.leTrans (Succ a) b c p q` |
| `<=`, `<` | `<` | `Nat.leTrans (Succ a) (Succ b) c p q` |
| `<`, `<` | `<` | `Nat.lessTrans a b c p q` |
| `↔`, `↔` | `↔` | `Iff.trans p q` |

(`p` proves `a R1 b` and `q` proves `b R2 c`.) A chain written as `trans` nested two deep, `Eq.trans a (Eq.trans b c)`, `Iff.trans h (Iff.trans k l)` or `(a.trans b).trans c`, gets the warning `L-PROOF-CHAIN`, which suggests a `calc` (with `_ ↔ q` lines for `Iff.trans`) (a `calc`'s own terms and a `rewrite`'s never warn; `examples/accept/proof-chain-warning.sw`, `examples/accept/proof-chain-calc.sw`). Examples: `examples/accept/calc.sw`, `examples/accept/calc-iff.sw`, `examples/reject/calc-*.sw` (`calc-iff-mixed.sw` for `↔` with an order). Design: [calc-rewrite.md](proposals/calc-rewrite.md) section 5.

### `rewrite`

`rewrite p then t` proves the goal from `t` by replacing, in the goal, the left side of the equation `p: a = b` by its right side. It spares you the motive: where `Eq.cong (x => (x + n) / d) p` spells out the expression around the change, `rewrite p` looks for `a` in the goal and works the motive out itself.

```
theorem stepZero ∀ (highest: Nat) (n: Nat):
    Bool.toNat (0 == 0) + ((Succ highest - 0) % Succ highest + n) / Succ highest
      = ((Succ highest - 1) % Succ highest + Succ n) / Succ highest :=
  rewrite Nat.modSelf (Succ highest), Nat.modSmall highest (Succ highest) (Nat.leRefl highest)
    then Eq.flipped (Nat.addDivSelf (Succ highest) n)
```

| form | meaning |
|---|---|
| `rewrite p then t` | `t` proves the goal with `a` replaced by `b` |
| `rewrite p` | the same as `rewrite p then byComputing`, against the whole goal; writing the `then byComputing` out is `L-REWRITE-THEN-COMPUTING` |
| `rewrite p, q then t` | `p`, then `q` on what is left, then `t`: `rewrite p then (rewrite q then t)`; writing it as `rewrite p then rewrite q then t` is `L-REWRITE-JOIN` |
| `rewrite <- p then t` | right to left: `b` is replaced by `a` |
| `rewrite p at h then t` | in `t`, the hypothesis `h` has its type with `a` replaced by `b` |
| `rewrite p at h` | the rewritten `h` itself, as a term |
| `rewrite p, q at h` | `p`, then `q` on what is left, in `h`'s type |
| `rewrite p at f x y` | the term `f x y` with its type rewritten (no `then`: there is no name to rebind) |

`rewrite` and `then` are reserved words. The body follows `then`, as in `if c then a else b`; `rewrite h in t` and `cases in t`, the spelling before D3648, are `E-PARSE`, "write `then`, not `in`" (`in` is only membership, `x in xs`). `at` is not: it is only special where a rule can end (outside brackets, inside a rule, and not as a field `r.at`). So a variable called `at` is an ordinary name, a rule may start with one (`rewrite at b h then t`, with `at` a lemma), and a rule that passes it as an argument puts it in parentheses, `rewrite f (at) at h`. The result is a `J` term, which the kernel re-checks; the kernel is unchanged.

- **`then` may end its line.** The lines below it, at the block's own column, are `t`, so `let` lines there belong to the `rewrite` (`examples/accept/rewrite-then-let-same-column.sw`).
- **Two spellings warn** (SW-3648). `rewrite p then byComputing` is `rewrite p`: without `then`, the goal the rules leave is closed by `byComputing`, the same check with the same budget (`E-REFL`'s note says so), so `L-REWRITE-THEN-COMPUTING` asks you to drop it; and `rewrite a then rewrite b` is `rewrite a, b` (`L-REWRITE-JOIN`). Both quick fixes ("Drop `then byComputing`", "Join into one `rewrite`") are offered by the editor and `check`'s `try:` lines. Only the goal form warns, not `at`, `repeatedly`, or a body in brackets, and `then byComputing` stays where the `rewrite` ends at a comma (a record field, a list element), since without it the comma would start another rule. `examples/accept/rewrite-then-warning.sw`.
- **The goal must be known**, without `at`. `rewrite` is checked against a goal: a definition's body, an argument whose type is fixed, a `calc` step, a `let` with a type. With none (`let h := rewrite p then t`), it is `E-REWRITE-NO-GOAL`; give the type with an ascription, `(rewrite p then t: a = b)`, or rewrite a fact's type instead with `at`. A `rewrite p` on a line of its own above a block's result is also without a goal (a statement's value is dropped): write `rewrite p then result` (`examples/reject/rewrite-no-goal-statement.sw`). In a `calc` step, `rewrite p` is checked against the step's line, `e(i-1) R e(i)`, and may rewrite either side.
- **`at`: rewriting a hypothesis.** `rewrite p at h` searches the type of `h` instead of the goal, by the same rules (below), and is `h` carried along `p`: a fact about `b` where `h` was about `a`. It never needs a goal, so it works in an untyped `let`, under `Eq.flipped`, or where the goal has computed past what you'd rewrite: in `d != 0` from `h: 1 <= d`, the goal after `e: d = 0` is `False = True`, with no `0` left in it, but `e => Bool.falseNotTrue (rewrite e at h)` rewrites `h` to `1 <= 0`, which computes to `False = True`. With `then t`, `h` is rebound for `t` (a `let`, so the old `h` is shadowed; a hypothesis whose type mentions the old `h` isn't changed). `then` needs a local name after `at` (`E-REWRITE-TARGET` otherwise); without `then`, any expression may follow `at`, such as a lemma applied to its arguments. To rewrite the goal too, nest: `rewrite p at h then rewrite p then t`. The errors are the goal's, about "the type of `h`". Examples: `examples/accept/rewrite-at.sw`, `examples/reject/rewrite-at-*.sw`; design: [rewrite-hypothesis.md](proposals/rewrite-hypothesis.md).
- **The rule** is any proof of an equation, with its implicit arguments left open if nothing fixes them (`[n: Nat] -> f n = g n` used as `rewrite h`). Explicit arguments left off its end are unknowns too, as if written `_`: `rewrite Nat.addComm` is `rewrite Nat.addComm _ _`. The equation's *left side* needs a function, constructor or variable at its head; an unknown function (`?g x`) is `E-REWRITE-RULE`, as is a proof that isn't an equation whatever its arguments.
- **Premises.** An argument of the rule that is a proof, left off or written `_` (`Nat.addSubCancel x n` needs `x <= n`), is found when the rule matches: by unification with the rest of the rule, else by a hypothesis in scope of exactly its type, else by `arithmetic`. An `[auto]` argument waits until the match has fixed what it is about (`rewrite Nat.modSmall`). Nothing proves it: `E-REWRITE-PREMISE`, naming the premise and the facts there were; give the proof in that argument's place. Examples: `examples/accept/rewrite-premises.sw`, `examples/reject/rewrite-premise-unproved.sw`.
- **Finding occurrences.** `rewrite` looks in two places. First in the goal as it is printed, with calls such as `isSafe report` kept; if the rule has open arguments, they are solved from the call's arguments (`rewrite isSafeCorrect _` finds `isSafe { levels = xs.reverse }`). It uses that result only if it is the same rewrite it would have made in the second place: no further copy of the left side is left inside a call, the rule's open arguments get the same values, and the rewritten goal checks. The next goal then keeps its calls, even one that computes at once because its arguments are known: where the goal holds such a call, the first place is searched with every call kept before it is searched with those computed, so after `rewrite same` with `same: b = k`, `depthAt k (grow 2 (Leaf x)) = b` becomes `depthAt k (grow 2 (Leaf x)) = k`, not the tree `grow 2` builds, and a side too large to compute (`grow 30 (Leaf x)`) is found as written rather than running out (SW-5989, `examples/goals/rewrite-keeps-calls.sw`, `examples/accept/rewrite-large-side.sw`). That includes a call an operation on numbers (`<`, `≤`, `+`, `*`) looked inside: `xs.length` on a `NonEmptyList` computes to `Succ xs.tail.length`, so `i < xs.length` computes to `i ≤ xs.tail.length` and `xs.length * xs.length` to `xs.tail.length + xs.tail.length * xs.length + 1`, yet both keep `xs.length` as written, and `rewrite same` with `same: xs.length = n` gives `i < n` and `n * n` (SW-6020, `examples/accept/rewrite-keeps-calls-under-arithmetic.sw`, `examples/accept/arithmetic-square-of-length.sw`). Otherwise it looks in the goal as it computes, as it always did, so a rule can still rewrite inside a definition the goal shows as a call. Between the two, where the left side is only inside a call, the first place is searched again with just the calls on the path to it unfolded, under the same checks: a call is opened if its arguments mention the left side's variables and its unfolding holds an occurrence, so `rewrite same` with `same: size items = size others` on `Parse.Follows … (() => line items) (() => line others)` opens only the left `line` (`examples/accept/rewrite-partial-unfold.sw`, [partial-unfold.md](proposals/partial-unfold.md)). If the second place finds nothing either, a result from the first place is used even though copies are left, and failing that, the first place is searched once more with every call kept, even one that computes at once because an argument is known: after `rewrite flat`, `(printer.write " ").words` is shown, but `printer.write " "` steps (`" ".isEmpty` is decided), and only this search finds `writeWords` (arguments open) there (SW-3529, `examples/accept/rewrite-visible-call-computes.sw`). In the first place, a candidate that computes to the left side but leaves one of the rule's open data arguments unsolved (one the left side's value doesn't depend on: `(?p.newline ?i).words` when a newline's words don't depend on the indent) is matched by the call's arguments instead, when they solve it; it was `E-UNSOLVED` (`examples/accept/rewrite-open-data-argument.sw`). An open proof argument (a premise, an `auto` argument) is still proved as described under "Premises", not taken from the call (`examples/accept/rewrite-premise-from-call.sw`); a rule found by neither search is `E-REWRITE-NOTHING` as before (`examples/reject/rewrite-nothing-either-reading.sw`). If the second search can't run because it runs out (the goal is too large once its calls are computed, `settle x 1000` unfolding a thousand stuck `if`s, or the comparisons use up the budget, below), so that the `rewrite` would fail with `E-RESOURCE` or `E-REWRITE-BUDGET`, a result from the first place is used without the checks that ran out, and the warning `W-REWRITE-UNCONFIRMED` says so. A copy left inside a call, or an open argument solved differently, then shows as an error in a later step; the proof term is still checked in full, so nothing false is accepted (`examples/accept/as-written-unconfirmed.sw`, `examples/reject/as-written-unconfirmed-*.sw`; [goal-as-written.md](proposals/goal-as-written.md) stage 4). Each search goes in pre-order, outermost first, left to right, and the search never looks inside an occurrence it has chosen. A subterm is an occurrence if it has the same head and number of arguments as `a`, is the same term or has the same type and *computes* to it (in the second search, and the first without the hidden-copy case). Matching the rule's open arguments is one-way: only the rule's own can be solved, and a candidate that fails leaves nothing solved. Every occurrence is replaced, then `t` is checked against the result. If there are none, it is `E-REWRITE-NOTHING`; the message shows the goal (after the rules before this one), what the left side computes to when that differs from how it is written (`Succ n / 1` is looked for as `Succ (Nat.divFuel n n 1)`), and whether the goal already holds by computing, as it does when an earlier rule already replaced what this one would have. If the term after `then` already proves the goal, the message says the goal computed past the rule and suggests dropping the `rewrite`. A rule for `/` also rewrites the `/` inside `x % 2`, since `%` computes to `x - x / 2 * 2`: rewrite the `%` rule first (AoC 2021 day 16 notes, SW-976 item 4).
- **Inside a function argument.** An occurrence that uses the variable of a function passed as an argument (`x * 1` in `List.map xs (x => x * 1)`) can't be replaced by `J`, which would need function extensionality. Instead `rewrite` uses the **congruence lemma** of the call the function is passed to, the same lemmas a `decreasing` recursive call inside a function uses (below: `List.mapCong`, `List.sumByCong`, …, found by name beside the function): it rewrites the function's body with its variable as a local, and the lemma turns that equation, for every value of the variable, into one between the two calls. A lemma may also give **facts** about the variable, which are hypotheses while the body is rewritten (so they prove a rule's premises): `FCongRange` gives `low: from <= x` and `high: x < until` where the list is `List.range from until` (and `FCongRangeFrom` gives `low: s <= x` and `high: x < s + c` for `List.rangeFrom c s`, which is what a range with a numeral start such as `List.range 1 (n + 1)` evaluates to), `FCongMem` gives `m: List.Mem x xs`. `rewrite` tries `FCongRange`, `FCongRangeFrom`, then `FCongMem`, then `FCong`, using the first whose left side matches the call. Inside a function, a rule whose premise isn't proved there isn't used there; a later rule may do it, and if nothing is rewritten it is `E-REWRITE-PREMISE`. So `rewrite Nat.mulOne _` proves `List.map xs (x => x * 1) = List.map xs (x => x)` by `List.mapCong`. It works through several functions inside each other (`List.map xs (x => List.map ys (y => x + Succ y))`), with `then`, `<-` and `at`, and for a function given as a partial application (`List.sumBy xs (f k)`, with a rule about `f k _`). The result is still an ordinary checked proof term.
  - **`_` for the variable.** The rule is elaborated again for each function, with its unknowns (`_`, implicit arguments) solved there, once per function: write `_` for an argument that is the function's variable, `rewrite Nat.mulSucc k _`. A rule with no unknowns (`Nat.mulSucc k i`, with `i` not in scope) doesn't look inside functions.
  - **Order.** Occurrences inside functions are rewritten first, a step each (outermost call first, its inner functions before its own body), then those that use no such variable, in one step.
  - **No lemma.** If an occurrence is there only inside a function passed to `F` and `F` has no `FCong`, it is `E-REWRITE-CONG`, naming the lemma and showing its statement for `F` (`examples/reject/rewrite-inside-function-no-lemma.sw`). Functions the compiler made (an effect's handler) aren't named; nothing is found there.
  - **Limits.** A variable bound by the goal itself (`f y` in `(y: Nat) -> f y = g y`) still can't be rewritten: introduce it first (`y => rewrite …`). Facts come only from the congruence lemma: one about the variable that a different lemma would give (a `filter`'s condition, say) needs that lemma by hand. The search sees definitions unfolded, so a call such as `List.sumBy xs f` is reached as `List.foldLeft …` and goes through `List.foldLeftCong`. An `[auto]` argument of a lemma used as a rule may need saying, `List.sumByAdd [c := Nat] _ _ _`. Examples: `examples/accept/rewrite-inside-function.sw`; design: [proof-automation.md §6.1](proposals/proof-automation.md).
- **Cost.** All the comparisons of one `rewrite` share a budget of evaluation steps. Running out is `E-REWRITE-BUDGET`, never "no match": it says the comparison was too expensive, not that the occurrence is absent. The message shows the part of the goal and the left side in notes, shortened (`STITCHWORT_FULL_TERMS=1` shows them whole). A part that is the same term as the left side (binder names and source locations aside) matches without computing, so the budget goes on parts that differ. State the step with `calc`, or rewrite with a more specific equation. `STITCHWORT_REWRITE_METRICS=1` prints, per `rewrite`, how many subterms were looked at, how many had the right head, how many comparisons ran and the steps they took.
- **The motive.** After the occurrences are replaced by a variable, the goal must still be a valid proposition (`E-REWRITE-MOTIVE`: the usual cause is an `auto` proof, such as the `i < xs.length` of `xs.getLt i`, that is about the term being replaced; rewrite a larger term that contains it, or use `calc`), and putting the left side back must compute to the original goal. A proof written in the goal as an argument of a definition, at a proof parameter whose type the rewrite changes, is carried along the rule when the motive is ill-formed otherwise, as a last attempt, so that it has the type its place then wants: with `e: f n = Some m` and `h: ∀ (k: Nat) => f k ≠ None`, `rewrite e` proves `Some ((f n).get (h n)) = f n`, where `h n` would still prove `f n ≠ None` and `Option.get` wants `x ≠ None`; `h n` is carried along `e` (a `J`) to a proof of `Some m ≠ None`. That is the `rewrite` twin of a `match` taking such a proof out as a variable (`match`, above), and under the goal's `∀`s the proof is carried where it is. Where an `if ok: p` uses its proof `ok` in its branch, only the test is replaced, after everything else has failed, and the branch keeps the proof of `p`: with `ok: lent ≤ owned`, `rewrite ok` proves `(if ok: lent ≤ owned then Some { owned, lent, ok } else None) = Some { owned, lent, ok }`, and `rewrite ok at h` does the same in `h` (`examples/accept/rewrite-if-branch-uses-proof.sw`). The goal after the step shows the branch, with the proof the compiler gave it written `…` (`Some { owned = owned, lent = lent, ok = … } = None`): any two proofs of `p` are equal, so it says nothing more. In the goal (not with `at h`), a branch that holds an `if` on the same test is taken to its branch too where the proof doesn't check without that, as one `match` or `cases` does (`examples/accept/rewrite-if-nested.sw`); the rule written again where nothing is left of the test but that proof is refused, saying so. `rewrite repeatedly` doesn't take that step with a rule of its list. A `rewrite` inside a rule's own proof (`rewrite repeatedly [e (rewrite ok)]`) takes it only where the list fails without it: the list runs first with that rule skipped, as a rule whose proof fails is, and again with the step if it doesn't close the goal (`examples/accept/rewrite-repeatedly-rule-proof-skipped.sw`). Neither does a goal with an unknown in it (`(_, rewrite ok)`); a rule is an equation, so for `¬p` or a joined condition `p ∧ q` use `cases`. Data is never carried: `t: Tagged (g n)` in `two (g n) t`, where `two` would then want a `Tagged x`, is still `E-REWRITE-MOTIVE`, since the rewritten goal would no longer be about `t`. Nor is a proof passed to a local function (`g d` with `g` a variable), and only the usual search over the goal as it computes does this, not the search as written (`examples/accept/rewrite-proof-term.sw`, `examples/accept/rewrite-generalise-proof-astar.sw`, `examples/reject/rewrite-motive-data-term.sw`). That second check fails only where comparison ignores something it shouldn't have, and is also `E-REWRITE-MOTIVE`.
- **What will surprise you.**
  - `rewrite p` in a `calc` step rewrites the whole step proposition, both sides, not just the expression on the line before. `<-` is therefore needed less often, but it is the only way to replace the right side by the left.
  - Every matching occurrence is replaced. There is no way to pick one; use `calc` to say exactly which form you want.
  - An occurrence can match without being there textually, because a term that computes to the left side matches. And the goal searched is the elaborated goal, which keeps definitions folded only until they can compute: a goal written `Succ m + n` is `Succ (m + n)` by then, and `x % d` has unfolded into `x - x / d * d` (so error messages may show `Nat.leq a b = True` for `a <= b`). A rule's left side is read the same way, so the two still agree.
  - The first match fixes the rule's open arguments. With `f n = g n` and a goal `f 1 + f 2`, only `f 1` is rewritten; `f 2` is a different instance. The search order is what picks the instance, and a chosen occurrence isn't searched inside: in `f (f 1)` with `n := f 1`, the inner `f 1` stays.
  - An occurrence found by being the same term can be of the wrong type: two copies of `x => x`, one for `Bool` and one for `Nat`, are the same term to the search, and a rule about the `Nat` one meets the `Bool` one first (`E-REWRITE-MOTIVE`: the goal with it replaced is ill typed).
  - `E-REWRITE-BUDGET` is about cost, not truth.
  - With proof irrelevance (any two proofs of a statement are equal, docs/core.md "Proof irrelevance"), a candidate that equals the left side only by its proofs being equal can match and then fail the round trip, as `E-REWRITE-MOTIVE`.

Examples: `examples/accept/rewrite.sw`, `examples/reject/rewrite-*.sw`. Design: [calc-rewrite.md](proposals/calc-rewrite.md) section 6; as built, its "As built" note.

#### `rewrite repeatedly`

`rewrite repeatedly [r1, r2]` rewrites the goal with the rules wherever they fit, as often as they fit, until none does, and then closes what is left (docs/proposals/simp-revisited.md, stage 1; D3647 for the name):

```
theorem regroup ∀ (xs ys zs: List Nat): ((xs ++ ys) ++ zs) ++ [] = xs ++ (ys ++ zs) :=
  rewrite repeatedly [List.appendAssoc, List.appendNil]

theorem reverseSnoc ∀ (xs: List a) (x: a): (xs ++ [x]).reverse = [x, ..xs.reverse] :=
  match xs with
    | [] => byComputing
    | [y, ..rest] => rewrite repeatedly [List.reverseCons, reverseSnoc rest x]
```

| form | meaning |
|---|---|
| `rewrite repeatedly [r1, r2]` | rewrite until no rule fits, then close the goal (below) |
| `rewrite repeatedly [r1, r2] then t` | the same, then `t` proves what is left |
| `rewrite repeatedly [r1, r2] then ?` | shows what is left, as a goal |
| `rewrite repeatedly [r1, r2] at h then t` | rewrites the type of `h` instead; `t` sees `h` rewritten |
| `rewrite repeatedly [r1, r2] at h` | `h` itself, its type rewritten (no `then`: any term after `at`) |
| `rules name := [r1, <- r2]` | a named set of rules, used as `[name]` or `[h, name]` (below) |

`repeatedly` is a word only directly after `rewrite` and before a `[`, so a rule called `repeatedly` is still a rule (`rewrite repeatedly then t`). The brackets are required, with at least one rule. `at h` is as for [`rewrite`](#rewrite): the rules rewrite the type of `h` (any term) instead of the goal, nothing is closed, and the result is `h` along the rewrites, rebound for `then t` (where `h` must be a local name, `E-REWRITE-TARGET` otherwise) or, without `then`, checked against the goal.

- **Rules** are what `rewrite` takes, each used left to right or, with `<-`, right to left: a proof of an equation with its arguments left open (`List.appendAssoc`), a hypothesis that is one (`steps`), a `Bool` fact (`h: isLayout piece` is `isLayout piece = True`, so it rewrites the test to `True`), and premises found as `rewrite` finds them (a premise that isn't proved means the rule doesn't fit there, not an error). **A definition's name**, `f`, stands for one step of it: its arm equations `f.eqK` ([Generated equations](#generated-equations)) where it has arms, leaving out arms whose patterns are constructors and that have no guard or overlap premise (a call on those computes already; a guarded arm is kept, since its call is stuck on the guard, and its guard is a premise found as `rewrite` finds it: from the context, or by computing, else the arm is skipped; `examples/accept/rewrite-repeatedly-guarded.sw`); otherwise `f x… = <its body>`, proved by `byComputing`. So `<- f` folds only where `f` has no arms, or arms that wait on something other than a constructor: to fold a call that computes at once, state the fold as a lemma and list that. A rule whose right side has an unknown its left side doesn't fix (`h: ∀ x y => f x = y + x`) is refused (below). There is no default set and no attribute: every `rewrite repeatedly` lists its rules, or names sets of them (D3639).
- **Rule sets.** `rules words := [writeWords, newlineWords, List.appendAssoc]` is a declaration, at the top level of a file, that names a set of rules; a `rewrite repeatedly` that lists `words` uses its rules in its place, in order (`[steps, words]`), and `<- words` turns each round. A set may name other sets, whose rules take their place. A set can't name itself, or another set that names it: its rules are fixed where it is declared, so a cycle has no rules to start from (`E-RULE-SET`). Its rules are names: lemmas, definitions (each standing for its arm equations, as above) and sets; a hypothesis or a lemma applied to arguments is `E-RULE-SET`, since a set means the same wherever it is used: list those in the call. Each rule is checked where the set is declared, as a call's rules are (`E-REWRITE-REPEATEDLY-RULE`). A set's rules are looked for only in the goal as written, never in what it computes to (the second pass below): a set is shared, so most of its rules don't fit a given call, and searching what the goal computes to for each of them was most of what a set cost (SW-3654). A rule the call needs found by computing is listed in the call itself, beside the set or instead of it (`[steps, newlineWords]`); listing it in both is fine. `examples/reject/rule-set-written-only.sw`. A set is a name like any other, imported and qualified as one (its value is `()`, which nothing uses). `rules` is a word only at the start of a declaration, before a name, so a variable called `rules` is still one. A set can share its name with a function dot notation reaches (`words` beside `Printer.words`): `p.words` is never the set, which has no fields or methods (`examples/accept/rule-set-named-like-field.sw`). Hover on a set shows its members, on its declaration and where a call names it; `stitchwort doc` has a page for it, its header the whole declaration.
- **No rules.** A definition listed by name whose arms are all unguarded constructor patterns gives no rules: a call on those patterns computes at once, so there is nothing left to rewrite with. If it is the only listed name, that is `E-REWRITE-NO-RULES`, at the name; when other names give rules, it is `W-REWRITE-NO-RULES` at the empty name and the call continues without it (`examples/reject/rewrite-repeatedly-no-rules.sw`, `examples/accept/rewrite-repeatedly-no-rules-warning.sw`). Close with `byComputing`, or list one of the definition's arm equations instead (`rewrite f.eq1`).
- **Unused rules.** A listed rule that never rewrote anything, or a set none of whose rules did, is `L-REWRITE-UNUSED` at the rule: an unused rule hides which ones the proof needs. A call checked once per case (`cases then rewrite repeatedly …`) warns only about a rule no case used. A set's rules aren't warned about one by one.
- **Expanding.** `stitchwort check --expand-repeatedly FILE` (or namespaces of a project) replaces each `rewrite repeatedly` in the files checked by the `rewrite` steps it made, and writes them back: `rewrite r1, r2, r1 then t`, with a set's rules by their shortest names, a definition's arm as `f.eq2` (a definition's own one-step rule is left out: it rewrites nothing `rewrite`'s search doesn't already read; a call that folds one, `<- f`, can't be written as `rewrite` steps and is left as it is, and the one-`rewrite repeatedly` form of a call checked per case lists it), the closer as `then h` or `then cases` when a hypothesis closed it, bracketed where a comma follows, and the closer alone when no rule applied. A call under `cases then` that rewrites differently in each case can't be one chain; it becomes one `rewrite repeatedly` with only the rules some case used. It checks without the check cache. In the editor the code action "Expand rewrite repeatedly" does the same for the call under the cursor (on its keywords or among its rules, a set's name included; the same words in a comment or a string aren't a call). Use it where a proof must not change when a set does, or to read what a call did. `examples/accept/rewrite-repeatedly-sets.sw`.
- **How it rewrites.** In two passes per goal. First the rules are tried in turn, in the order listed and round again, each looked for only in the goal as written ([`rewrite`](#rewrite), "Finding occurrences"). When none fits so, the goal is closed if it can be (without `then`); otherwise each rule listed in the call (not one of a set's) is looked for in what the goal computes to as well, by `rewrite`'s full search, and the first that fits starts the first pass again. A rule that fits rewrites every occurrence of the instance it found, as `rewrite` does; one that doesn't is skipped, and isn't tried again in the same pass until another rule has changed the goal. It stops when no rule fits either way. A rewrite that leaves the goal as written as it was (a definition's step found where it has computed already) doesn't count as one. The rules aren't confluent, so the order matters: a rule about `p.words`, which computes to `p.written ++ …`, has to fit before `List.appendAssoc` regroups that `++`; list them in two `rewrite repeatedly`s (`… then rewrite repeatedly [List.appendAssoc]`) when the first pass would otherwise get there first.
- **Closing**, without `then`, by the first of: both sides compute to the same value (`byComputing`); two hypotheses contradict each other; a hypothesis, or a part of one, has the goal's type; the goal is a conjunction each of whose parts closes one of these ways, or is such a conjunction in turn, proved by the pair of their proofs (SW-4472, `examples/accept/rewrite-repeatedly-conjunction.sw`; `--expand-repeatedly` writes it as `then cases`). These are `cases`' closers ([Closing a case](#cases)) without splitting, `arithmetic` or deciding: for those write `then arithmetic`, `then cases`.
- **`then t`, stated** (D3656, from readable-proofs.md R7). What the rules leave is not written in the proof, so a `t` that relies on its exact form breaks far from the cause when a rule changes. `t` should state it (an ascription `(t: P)`, a typed `let`, `calc`) or be a closer that doesn't depend on the form (`arithmetic`, `algebra`, `cases`, `byComputing`, `byDecision`, `?`, another `rewrite repeatedly`); any other `t` is `W-REWRITE-REPEATEDLY-UNSTATED`.
- **Bad rules** are refused where they are listed, before anything is rewritten, as `E-REWRITE-REPEATEDLY-RULE`: one that isn't an equation; one whose left side has no head to look for (an unknown); one whose right side has an unknown its left side doesn't fix (an argument other than a proof, left off: give it, `h _ 3`); one that would rewrite forever by itself, its right side holding an instance of its left (`Nat.addComm`: reordering a sum is `algebra`'s job); and a definition by arms with no arm equation generated.
- **Budget.** At most 500 rewrites. Past that it is `E-REWRITE-REPEATEDLY-BUDGET`, with the last rules applied and the goal now. When the same rules bring the goal back to what it was, it says they go round in a cycle (`there`, `back` undo each other's work); when the rules repeat but the goal keeps changing (`g 600` to `h 599` to `g 598`, `examples/reject/rewrite-repeatedly-budget-walk.sw`), it says so. Each rule's search has `rewrite`'s own evaluation budget, and running out of that is `E-REWRITE-BUDGET`, as for `rewrite`.
- **When it doesn't close**, it is `E-REWRITE-REPEATEDLY`: what is left (as written, with what it computes to where that differs), where its sides first differ, the rules that applied with how many times each, and for each one that never did, why: found but its premise not proved (say), or never found.
- **The proof** is the `J` chain the same `rewrite`s would write, then the closer's term; the kernel checks it, and nothing new is trusted.
- **Steps.** `stitchwort goal --at` on a rule shows a rewrite it made, `step 2 of 3 of `rewrite repeatedly`, by `List.appendAssoc``, with the goal before and after and the rule as used; `--json` lists every step (form `rewriteRepeatedly`).
- **Cost.** A rule whose left side is in the goal as written is found cheaply; one found only in what the goal computes to compares by computing, which for a lemma about a call that unfolds into a large term (the toy formatter's `writeWords`) is most of the time a `rewrite repeatedly` takes; hence the two passes. `STITCHWORT_REWRITE_METRICS` prints, per rule tried, the pass, whether it applied, the evaluation steps its search used and its time.

Examples: `examples/accept/rewrite-repeatedly*.sw`, `examples/reject/rewrite-repeatedly-*.sw`, `examples/goals/rewrite-repeatedly-then-goal.sw`. Design: [simp-revisited.md](proposals/simp-revisited.md).

#### Patterns in `let` and lambdas

`let` and a lambda's parameters take patterns too:

```
let (q, r) := (n / 7, n % 7)
let MkPair a b := p                -- a constructor's arguments need no brackets
let MkSize { width, .. } := s      -- a constructor's fields by name
let { name, .. } := p
let (a, b): (Nat, Nat) := e       -- the right-hand side is checked against the type
let _ := e
(a, b) => a + b
acc (k, v) => acc + v
{ name, .. } => name
```

`let p := e` followed by the rest of the block means `match e with | p => rest`, and a lambda's pattern parameters are matched against its arguments in the same way. `let x := e` and `let (x) := e` are the ordinary `let`.

A pattern made only of tuples, records, variables and `_` is instead projections, outside a proof: `let (a, b) := e` is `let a := e.fst` and `let b := e.snd`, with `e` computed once (in a hidden `let`, unless it's a variable). So a function using one computes even when `e` is unknown: after `def sw (p: (A, B)): (B, A)` whose body is `let (a, b) := p` then `(b, a)` on the next line, `sw p` is `(p.snd, p.fst)` by `byComputing`. Where the expected type is a proposition (a proof), a pattern on data stays the `match`, which splits `e` into a pair and so refines the goal ([proposals/let.md](proposals/let.md) §7, §A.7). A pattern on a proof (of `∧`, or a record or one-constructor proposition of proofs) is projections there too: `let (below, above) := bounds x` is `let below := (bounds x).left` and `let above := (bounds x).right`, and the goal is left as it was. A `match` would generalise the goal and every hypothesis over the proof, which costs a read-back of each and refines nothing unless the goal mentions the proof. Where it does and the rest of the proof needs it refined (a goal that computes on the proof), the `let` is the `match` after all, so a proof never fails for being projections (`examples/accept/let-proof-projections.sw`).

On a proof of `∃` or `∧` a tuple pattern is that proof's constructor, `Witness` or `Both` ([Proof tuples](#proof-tuples-building-and-opening--and-)): `let (n, big, square) := lemma xs` opens `∃ (n: Nat) => n > 2 ∧ n * n = 49`, and `(a, b) => …` takes a proof of `p ∧ q`. On `∃` that is the one-arm `match`, as Lean's `obtain ⟨n, big, square⟩ := …` is; on `∧`, projections (above).

A thunk `() => e` doesn't match at all: its parameter is a `()`, and the lambda is the plain `_ => e` (with the parameter's type `()`), so the same thunk written twice is the same term, and a law about `() => xs.map f` in a theorem's statement applies to `() => xs.map f` written in its proof (`examples/accept/reify-thunk-in-proof.sw`). Only where the type after it mentions the parameter (`(u: ()) -> P u`) is it matched, so that the goal becomes `P ()`.

The one-alternative `match` must cover every value of the type, or the `let` is `E-LET-REFUTABLE`: coverage is by the type, not the value, so `let Some x = Some 3` is rejected by design. On a block's line, add `else` and what happens otherwise ([`let … else`](#let--else-a-pattern-or-another-way-out)), or use `match`. Elimination of proofs still applies (`E-PROP-ELIM`). In a block with abilities, the right-hand side runs once, in order, before the rest.

Limits:

- a record pattern in a lambda needs its type known where the lambda is checked, as `p.name` does;
- a pattern `let` that isn't the whole right-hand side is lifted like a `match`, so it isn't available in `partial` functions, data or ability declarations, or the REPL.

Examples: `examples/accept/let-patterns.sw`. Design: [syntax-conveniences.md](proposals/syntax-conveniences.md) section 5.

### `arithmetic`

`arithmetic` is a proof of a linear arithmetic fact about `Nat`s and `Int`s, found by the compiler from the facts in scope and checked by the kernel:

```
theorem stacked ∀ (id: Nat) (lastTo: Nat) (rFrom: Nat) (h1: id <= lastTo) (h2: lastTo + 1 <= rFrom): id < rFrom :=
  arithmetic

theorem topGe: (z: Nat) -> (rs: List Range) -> z <= rs.foldLeft z (m r => Nat.max m r.to)
  | z, []        => Nat.leRefl z
  | z, [r, ..rs] => arithmetic [Nat.leMaxLeft z r.to, topGe (Nat.max z r.to) rs]
```

| form | meaning |
|---|---|
| `arithmetic` | proves the goal from every arithmetic fact in scope |
| `arithmetic [e1, e2]` | the same, with the facts `e1` and `e2` (any proofs, such as a lemma applied to its arguments) added |

`arithmetic` is a keyword and a term, like `byComputing`: it can be a definition's body, a `calc` step's proof, an argument whose type is fixed, or `(arithmetic: x * 3 = x + x + x)` given to `rewrite`. Where nothing says what it proves (`let p := arithmetic`) it is `E-ARITHMETIC`. The proof it writes is an application of `Std.Omega.prove` (or `Std.Omega.proveEq` for an equation, `Std.Omega.proveIntEq` on `Int`) to the facts and goal as syntax, a certificate saying how to combine them, `byComputing` (the kernel running the library's checker) and the facts' proofs; nothing new is trusted. Design and as built: [omega.md](proposals/omega.md).

- **Goals.** `a <= b`, `a < b` and `a = b` between `Nat`s or between `Int`s, and `Void` (the facts contradict each other). Any other goal (a `Bool` equation, `xs = Nil`, a type of data) is proved when the facts contradict each other, so `Void.impossible arithmetic` is just `arithmetic`. Around those: `Not p` (proved as `h => …` with `h: p` as a fact), `And p q`, `Nat.LexLess a1 a2 b1 b2` (a lexicographic `decreasing` obligation: `a1 < b1`, else `a1 = b1` and `a2 < b2`), `(p && q) = True`, `(p && q) = False` and `(p || q) = False` (by cases on `p` for the first), `not p = True`/`False`, `Nat.leq a b = False` (from `b < a`), `Int.leq a b = False` and `Int.less a b = False`, and a decided proposition `d.holds = True`/`False`, which is how `a <= b` inside `&&` and `a == b` come out. A disjunction, `Or p q` or `(p || q) = True`, is proved by cases (`Bool.inspect`) on the `Bool` that decides one side (`p = True` itself, or `Nat.equal a b` for `a = b`): where it's `True` that side holds, and where it's `False` the other side is proved with that as a fact; if neither side is decided that way, one side is proved alone, splitting the facts' disjunctions first if it must. A goal is read as it computes, so `x < 0` is `False = True` and `2 < 3` is `True = True`, both fine.
- **Arithmetic.** `+`, numbers, `Succ`, and multiplication by a number on either side: `x * 3` and `3 * x` (which computes to `x + (x + x)`; `k * x` is taken for any `k` when `x` is a sum, a product or a call, which `k * x` computes to `k` copies of; for a variable `x`, `k * x` stays as it is and is taken for `k` up to 1000, and a larger `k` is `E-ARITHMETIC` with a note to write `x * k`; `examples/accept/arithmetic-large-left-multiplier.sw`, SW-5680). Truncated subtraction `a - b`, `Nat.max a b` and `Nat.min a b` (also after `max` and `min` have computed to their `if`) are atoms `arithmetic` knows more about: what always holds (`a - b <= a` and `a <= (a - b) + b`; `a <= Nat.max a b`; `Nat.min a b <= a`, and the same for `b`) and, when it has to, the two cases (`b <= a` and `(a - b) + b = a`, or `a < b` and `a - b = 0`; `max` and `min` are one side or the other). A product of two unknowns `x * y` is an atom, the same atom as `y * x` (by `Nat.mulComm`), but `(x * y) * z` and `x * (y * z)` are different. Anything else of type `Nat` is an **atom**, an unknown `arithmetic` knows only to be at least 0: `List.length xs`, `r.to`, a division by an unknown, a call. An atom whose value is too large to write out (`depthAt k (grow 30 (Leaf x))`, where `grow 30` has 2^30 nodes) is written as the call, so a fact in scope that mentions one is no resource error, whether the goal needs it or not (SW-5986, `examples/accept/arithmetic-large-fact-atom.sw`). `x / k` for a positive number `k` is an atom with the facts `(x / k) * k <= x` and `x <= (x / k) * k + (k - 1)` (SW-997), and `x % k` computes to `x - (x / k) * k`, so `(x / 3) * 3 <= x` and `x % 3 < 3` are `arithmetic`. `x / 0` is an atom with the fact `x / 0 = 0` (`Nat.divFuelZero`), so `x % 0 = x` is `arithmetic` too (SW-1669). A call stuck on an unknown solved since is computed again first, so a field of a record that is written out, `{ row = 1, column = 0 }.row`, is `1` even when the record was only known after the goal was. Two atoms are the same if they're the same term or the compiler can quickly show they compute to the same value; otherwise they're different, which can lose a proof but never makes a wrong one. So `get xs i h1` and `get xs i h2` are different atoms unless they compute to the same thing.
- **Facts** are every hypothesis in scope (parameters, pattern variables, `match e:` and `if h:` equations, `let`s, local theorems) and the listed terms whose type, after computing, is `a <= b`, `a < b`, `a = b` on `Nat` or `Int`, `Int.leq a b = False`, `Int.less a b = False`, `Not (a <= b)`, `Not (a < b)`, `Not (a = b)` (also written `a != b`; `arithmetic` splits it into `a < b` or `b < a` when it has to), `And p q`, `Not (Or p q)` (read as `Not p` and `Not q`: what the `else` branch of `if h: p || q` holds; SW-7701, `examples/accept/or-else-branch-knows-neither.sw`), `(p || q) = False` where `q` was checked knowing that `p` is false (the unnamed `if i >= xs.length || xs.getLt i == x`, whose `else` branch then knows `¬p`, and that `q` is false given it; SW-7755, the same example), a record of proofs (a `type … : Prop = { … }`, read as its fields; SW-5046, `examples/accept/record-of-proofs-facts.sw`), `(p && q) = True`, `Nat.leq a b = False`, `Nat.equal a b = True`/`False`, `(p || q) = False`, `not p = True`/`False`, or `d.holds = True`/`False` of one of these (so `a == b` and `a != b` on `Nat` or `Int`; on `Nat`, `a == b` computes to `Nat.equal a b`). A disjunction, `Or p q`, `(p || q) = True` or `(p && q) = False`, is split, as Lean's `omega` does (`splitDisjunction`): if the facts without it don't give the goal, `arithmetic` proves it in each case, with that case's side as a fact (`Or.elim`, `Bool.orElim`), splitting further disjunctions in each case as it needs, at most 8 splits in all (2 for `auto`). The others are ignored. The proof fields of a record in scope are facts too (SW-7655, `examples/accept/arithmetic-record-fields.sw`): with `weight: Weight` in scope, where `type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }`, `weight.ok` is read without `let ok := weight.ok` or `arithmetic [weight.ok]`, and so are `n.fits` of a `SafeNat` and `byte.small` of a `Byte`. That goes for a parameter, a pattern variable or a `let` whose type is a record that holds data (one constructor, in `Type`), and for a field of it that is such a record (`parcel.weight.ok`, the components of a pair), two records deep; not for a record a function returns (`(f x).ok`: name or list it). They are read only once the goal has failed without them, so a proof that didn't need them is the same proof at the same cost, and only by `arithmetic` as written, not where `cases` or `auto` try it; at most 64 proof fields a call: past that the failure message says so, and the field wanted is named or listed as before. That second try is bounded too: records whose fields take too much work leave the first failure, with a note saying so (`examples/accept/arithmetic-costly-record.sw`). An abstract type's proof fields are read only in its home (`examples/projects/reject/abstract-type-arithmetic`). A false statement's model respects them: for `a.grams + b.grams < 60000` it is `a.grams = 30000, b.grams = 30000`, weights the type allows. A quantified fact (`(id: Nat) -> covered rs id = True -> id < b`) is used by applying it: `arithmetic [b id h]`. The emitted proof mentions only the facts it uses.
- **`Int`.** As Lean's `omega` does, `Int` and `Nat` arithmetic meet in one problem: an `Int` atom may be negative, and `n.toInt` (which computes to `OfNat n`) is the `Nat` term `n` inside, so its atoms keep their `0 <= x`: `n.toInt - 1 < n.toInt` and, from `n.toInt <= 3`, `n <= 3`. On `Int`: `+`, `-` (`x - y` computes to `x + Int.neg y`), negation, numbers (negative ones too), multiplication by a number on either side (`3 * x`, `x * (-2)`), and `x / k` and `x % k` for a nonzero number `k`, which are atoms with `k * (x / k) + x % k = x`, `0 <= x % k` and `x % k < |k|` (`Int.divAddMod`, `Int.modNonneg`, `Int.modLtAbs`), so `(3 * k) / 3 = k` and `(3 * k) % 3 = 0`. `x / 0` and `x % 0` compute to `0` and `x`. `x * y` and `y * x` are one atom by `Int.mulComm`. `Int.natAbs t` is a `Nat` atom which, when the goal doesn't follow without it, is split on as the disjunction `Int.natAbsDichotomy t`, `(0 <= t ∧ (Int.natAbs t).toInt = t) ∨ (t < 0 ∧ (Int.natAbs t).toInt = 0 - t)`, like a disjunction among the facts (one split each, within the limit of 8), so `(x + y).natAbs <= x.natAbs + y.natAbs` and, from `x.natAbs <= 3`, `x <= 3` are `arithmetic` (SW-1650); a goal with many sizes may need their lemmas listed instead (`arithmetic [Int.natAbsAdd x y]`). `Int.toNat`, `Int.sign` and a division by an unknown are atoms with no facts. Example: `examples/accept/omega-int.sw`.
- **`new` types** (docs/proposals/microtypes-2.md, stage 2). A `new` type over `Nat` or `Int` ([New types](#new-types)) is read as its number: `a.value` is the atom for `a`, the derived `a < b` and `a <= b` are `a.value < b.value` and `a.value <= b.value` (the order is `Ord.byKey T.value T.ext`), `T n` has the value `n` by computing, and an equation `a = b` between two of them is `a.value = b.value`: as a goal, proved for the values and carried back by `Eq.cong T` (`T a.value` is `a` by record eta), and as a fact, `Eq.cong T.value h`; `a != b` likewise, as `e => h (Eq.cong T e)`. So `∀ (a b: Seconds) (h1: a <= b) (h2: b <= a): a = b`, `a.value + 3 < b.value` → `a < b` and `a < b` → `a != b` are `arithmetic` (`examples/accept/omega-new-types.sw`). Only `new` types are read this way, not other one-field records, and a failure names the goal as read, `a.value = b.value`.
- **Whole numbers.** `arithmetic` knows the unknowns are whole: from `2 * x <= 3` it gets `x <= 1`, `2 * x = 1` is a contradiction, and when the facts only have fractional solutions it tries a few levels of case splits (`x <= v` or `x >= v + 1`).
- **When it fails** it is `E-ARITHMETIC`, listing the facts and atoms it used and saying which of these it found. With more than twelve facts, or twelve atoms, it lists those joined to the goal (a fact that mentions one of the goal's atoms, then a fact that mentions an atom of such a fact, and so on), nearest first and at most twelve, and ends the list with how many it left out: `` … and 58 facts about other values, which share none with the goal directly or through another fact (left out for length: `--full-goals` lists them) ``. Every fact was still used; only the message is shorter (`examples/reject/arithmetic-facts-through-another.sw`, `examples/reject/counterexample-many-records.sw`). None of them is a counterexample to the goal; each says why the search stopped:
  - *an integer model of the arithmetic abstraction*: whole values for the atoms that satisfy every fact and the goal's negation (with atoms like `x * y` or `List.length xs` treated as unknowns, so it may not be a real counterexample);
  - *a rational model of the relaxation*: only fractional values were found, and the case splits didn't rule them out;
  - *unsupported structure*: the goal isn't in the fragment above and the facts don't contradict each other, or (as a note) an atom such as `x * y` is outside it;
  - *budget exhausted*: the search made its limit of rows; nothing is claimed.
- **Not yet**: `if`, and `Int.toNat` or `max`/`min` on `Int` as more than atoms. A goal that is a `Bool` equation between comparisons (`(a <= b) == (c <= d)`) is stage 3.

Examples: `examples/accept/omega-basics.sw`, `examples/accept/omega-stage2.sw`, `examples/accept/omega-int.sw`, `examples/accept/omega-nat-abs.sw`, `examples/accept/omega-division.sw`, `examples/accept/omega-day05.sw`, `examples/reject/omega-*.sw`.

### `algebra`

`algebra` is a proof of an equation between `Nat`s, `Int`s, or numbers of a commutative ring (`Mod n`, or any type with a `CommutativeRing` instance) whose two sides are equal as polynomials: equal once products are multiplied out and like terms collected. The compiler writes the proof and the kernel checks it:

```
theorem square ∀ (x: Nat): (x + 1) * (x + 1) = x * x + 2 * x + 1 := algebra

theorem pairsStep ∀ (n: Nat) (p: Nat) (h: p + p + n = n * n): (n + p) + (n + p) + Succ n = Succ n * Succ n := algebra [h]

theorem writeTimesMul ∀ (k: Nat) (b: Nat): (n: Nat) -> writeTimes k b n = b * multiplier k n
  | Zero   => algebra
  | Succ n => rewrite writeTimesMul k b n, multiplierSucc k n then algebra
```

| form | meaning |
|---|---|
| `algebra` | proves the goal `a = b` |
| `algebra [h1, h2]` | the same, using the equations `h1: l1 = r1`, `h2: l2 = r2` (any proofs): it proves `a + r1 + r2 = b + l1 + l2`, or the same with some `l`s and `r`s swapped, and cancels |
| `algebra [4 * h1, -h2, c * h3]` | with coefficients: `a - b` must be `4 * (l1 - r1) - (l2 - r2) + c * (l3 - r3)` as polynomials |
| `(algebra: a = b)` | states what it proves, for `rewrite` or anywhere the expected type isn't known |

`algebra` is a keyword and a term, like `arithmetic`: a definition's body, a `calc` step's proof, an argument whose type is fixed (`Nat.leCongRight x y z algebra h`), or `rewrite (algebra: i + (p + q) = i + p + q)`. Where nothing says what it proves (`let p := algebra`) it is `E-ALGEBRA`. The proof it writes is `Std.Ring.proveNat env a b byComputing` (or `proveInt`, or `proveNatWith`/`proveIntWith` with the hypotheses; in a commutative ring, `Std.Ring.prove` and `Std.Ring.proveWith` at the type's instance), where `a` and `b` are the sides as syntax over numbered atoms; `byComputing` is the kernel computing both normal forms and finding them the same. `Std.Ring`'s soundness theorems are proved, with no axioms, so nothing new is trusted. Design and as built: [proof-automation.md](proposals/proof-automation.md) §6.2.

- **Arithmetic.** `+`, `*`, numbers and `Succ`; at `Int` also `-`, negation, `x.toInt` (so `(x + y).toInt` is `x.toInt + y.toInt`) and literals like `-3`. `Nat.pow e n` with a number `n` is multiplied out; with an unknown exponent it is an atom, but a call that computes to arithmetic is read as what it computes to, so `Nat.pow 10 (Succ k)` is `Nat.pow 10 k * 10`.
- **Commutative rings** (D3953; docs/proposals/ring-algebra.md, stage 1). At any other type `algebra` looks for a `CommutativeRing` instance (`import Std (CommutativeRing)`; std/Ring/CommutativeRing.sw). The interface has `Neg` (so `Sub` and `Add`) and `Mul` as parents and adds the laws `mulComm` and `mulAdd`, `ofNat: Nat → a` with `ofNatZero` and `ofNatSucc`, and `pow: a → Nat → a` with `powZero` and `powSucc`. `Int`, `Mod n` and `Rat` have instances (`Int.instCommutativeRing`, with `Int.pow`; `Mod.instCommutativeRing`; `Rat.instCommutativeRing`). There `+`, `*`, `-`, prefix `-`, `Add.zero`, `Mul.one`, `CommutativeRing.ofNat e` (with `e` read as a `Nat` side) and `CommutativeRing.pow x k` with a number `k` up to 64 are the ring's operations, and so are `Mod n`'s own functions where its `+` is written: `Mod.add`, `Mod.mul`, `Mod.sub`, `Mod.neg`, `Mod.zero`, `Mod.one`, `Mod.ofNat` and `Mod.pow`, and `Rat`'s of the same names (`Rat.add`, …, `Rat.pow`). Generic code over `[auto ring: CommutativeRing c]` works the same way. A coefficient is any value of the type (`algebra [(a + b) * h]`, `Std.Ring.scaleIn`). Coefficients aren't reduced modulo `n`: `x + x + x = Mod.zero` in `Mod 3` is refused. A type with no instance is `E-ALGEBRA`, with a note naming the interface. `Int` and `Nat` keep their own route. A library file that writes `algebra` and is built on `Rat`'s or `Mod`'s file loads std/Ring/Generic.sw itself (SW-6224), so std files can use `algebra` at those types (std/Rat/Field.sw does); the files `Generic.sw` is built on, and the files with the instances, can't (they would be a cycle), and use `algebra` at `Nat` and `Int` only. The interface's derived facts (`CommutativeRing.addZero`, `mulZero`, `negNeg`, `negAdd`, `mulNeg`, `subEq`, `ofNatAdd`, `ofNatMul`, …) are proved once for every instance (`examples/accept/ring-commutative.sw`, `examples/reject/ring-mod-different.sw`, `examples/reject/ring-no-instance.sw`).
- **Atoms.** Anything else is an unknown: `List.length xs`, `f x`, `multiplier k n`, `x / 2`, `x % 10`, and `a - b` between `Nat`s (truncated subtraction isn't a ring operation; `arithmetic` knows about it). Two atoms are the same if they're the same term or the compiler can quickly show they compute to the same value, as for `arithmetic`.
- **Hypotheses** must be equations of the goal's type. Each entry is a hypothesis with an optional coefficient in front, any `Nat` or `Int` expression of the goal's type (`4 * h`, `x * h`, `(a - b) * h`), and an optional `-` (`-h`, `-4 * h`), which uses it turned round; an entry may also be a sum or difference of these (`3 * h1 - h2`). Coefficients multiply (`2 * (x * h)` is `2 * x` times `h`). With `algebra [c * h]`, `h: l = r` is used as `c * l = c * r` (`Std.Ring.scaleNat`, `scaleInt`), so the check is that `a - b` is the combination `Σ cᵢ (lᵢ - rᵢ)`, as in Mathlib's `linear_combination`. An entry with no `-` written is tried both ways round, with up to six such entries; with more, only as written. An entry with a `-` is used as written.
- **When it fails** it is `E-ALGEBRA`, with both sides' normal forms (highest degree first, in the program's own names) and what the left side has more or less of; with hypotheses, the sides are the ones with the hypotheses added, and a last note shows what is left over: the goal's left minus its right, minus the combination, which has to be 0. A note names each atom that looks like it should have been arithmetic (`a - b`, `x / 2`, a power with an unknown exponent), and when the statement is false for small values the counterexample note shows them.

Examples: `examples/accept/ring-basics.sw`, `examples/accept/ring-coefficients.sw`, `examples/accept/ring-commutative.sw`, `examples/reject/ring-*.sw`.

### `cases`

`cases` is a proof by cases. It splits on what the goal, or a fact, is stuck on, and goes on in each case until every case is closed:

```
theorem orComm ∀ (a: Bool) (b: Bool): (a ∨ b) = (b ∨ a) := cases

theorem andLeft ∀ (a: Bool) (b: Bool) (h: (a ∧ b) = True): a = True := cases

theorem ieeeLtLe ∀ (x: Float) (y: Float) (h: Float.ieeeLt x y = True): Float.ieeeLe x y = True := cases

theorem parseSmallSome ∀ (s: Text) (t: Text) (v: Nat) (h: parseSmallOption s t = Some v): v <= 10 := cases
```

| form | meaning |
|---|---|
| `cases` | the three steps below, until each case is closed |
| `cases then t` | the same, trying the proof `t` in each case first (before splitting it further) |
| `cases x, y then t` | splits only `x`, then `y` (and their fields, where `t` needs it); opening and closing as above |
| `cases x, y` | the same, closing each case without `t` |

`cases` and `cases then t` are a keyword and a term, like `arithmetic`: a definition's body, a `calc` step's proof, or an argument whose type is fixed (`f x cases`; as an argument, `cases then t` is written in brackets, `f x (cases then t)`, since its body runs to the end of the expression). Where nothing says what it proves (`let p := cases`) it is `E-CASES`. `cases` is a reserved word (the word `cases` stays free for `Text.split`). The proof it writes is the `match` you would have written, a case tree of `case` and `J`, and the kernel re-checks it; nothing new is trusted. Design: [cases-closing.md](proposals/cases-closing.md) §4, [simp.md](proposals/simp.md) (stage 1).

**At each case, three steps, in this order.**

1. **Open the facts**, without branching. Every hypothesis is a fact, named or not, and what it reads as ([Readings](#readings-reading-and-read)) is its type. A conjunction, a record of proofs or a test fact (`(a && b) = True`) gives its parts, taken apart in turn (to eight levels; past that, a goal `t = True` that is a side of a `&&` still closes). `held: ∃ (d: Dir) => P d`, or an `∃` that is a part of one (`held: n = 5 ∧ ∃ (d: Dir) => P d`), gives a witness, shown `d✝` (a name a proof can't write), and `P d✝` and each side of its `∧`s as facts, the proof being `Exists.elim held (d fact => …)` (`examples/accept/cases-exists-fact.sw`, `cases-exists-part.sw`). An equation of one constructor on both sides, `Some a = Some v`, gives one equation per field that differs; one with a variable side, `x = t`, puts `t` in place of `x` in the goal (under binders too) and in every hypothesis that mentions it, so `h: Stable x = Stable y` proves `f x = f y`. An equation with no variable side (`f x = f y`) stays a fact the closers use and nothing rewrites with; neither does a `x = y` you wrote yourself (a `rewrite` does that). An implication `h: P → Q` whose premise `P` holds in the case (its sides compute to the same value, as `b = True → …` once `b` is split) adds `Q`.
2. **Split**, where nothing closes the case, in this order. A fact `A ∨ B`, neither side known: a case with `A` and one with `B`, each a fact (`A ∨ B ∨ C` makes three); a `cases` that split one and failed tries again without. What the goal is stuck on: a variable or call of a type with two or more constructors (`Bool`, `Option`, a variant type), the innermost one, so `Float.isNaN x` is split rather than the `Nat.equal` it calls; a record only when nothing else is left; never a recursive type (below), a proposition, an indexed family, or what `Int`'s own arithmetic is stuck on (`arithmetic` and `algebra` reason about that). What a fact waits for: a hypothesis whose own type is a proposition stuck on a value (`connects: Connects shape d` splits `shape`, after which `connects` is an `∨`), or an equation with no constructor side (`d.opposite = d` splits `d`). Then the *last resort*, a number a definition compares with numbers (split into those numbers and the rest), or a recursive value (a list) split once, never a part of an earlier split of its type, and the *fallback*, a variable the goal mentions, the one with the fewest constructors (`key ∈ keys` for an enumeration `key`; marked "(fallback)" in messages). Each split is a case of its own, with its equation named `%case1`, `%case2`, … and the goal and every hypothesis that mentions the value rewritten. `cases then t` first splits the condition of the first visible `if` in the goal, so `t` sees the goal as it is shown.
3. **Close**, before each split and in each new case, in this order: both sides compute to the same value (`byComputing`); a contradiction (two different constructors, `e = True` beside `e = False` for the same `Bool` `e`, or a hypothesis with no variables, as written, whose decision procedure says it is false, with the proof `Decidable.refute d byComputing held`: `held: "ab" = "ac"` proves `Void`, but not one that mentions a variable, which splitting settles); a hypothesis, or a part of one, of the goal's type; `t`; a conjunction, or a record of proofs, each of whose parts closes so (the pair of their proofs); an implication applied once to a hypothesis that is its premise (`f: a → b → c` with `x: a` and `y: b` gives `c`; never chained, which is `byFacts`); and, when nothing is left to split, `arithmetic`, then the goal's decision procedure (found as for an `[auto h: P]` argument; `False` doesn't fail the case). A goal that is an `↔` is proved as its two directions, each this `cases` under its hypothesis and sharing one budget, and a goal `A ∨ B` by the first side that a closer without a split proves, left first (nothing is searched). A `cases` that fails with a variable in scope whose type has no constructors (`Empty`, `Void`, or the operation of a row with no abilities left, which a computation taken apart as data binds) tries once more, closing each case that has one by it, after the closers above. One that took a stuck call with abilities apart as data then tries again, splitting what the call tests inside before the call, a text pattern (`"Bearer " ++ token`) one character at a time (`examples/accept/cases-inside-a-helper.sw`). Neither is made while the goal holds an unknown the rest of the proof may settle, nor for a `cases` inside the `t` of another until that one makes the same try, since there a failure says to wait or go on another way (`examples/accept/cases-failure-is-information.sw`, `examples/accept/cases-empty-in-scope.sw`, `cases-no-operations-left.sw`; it proves a proposition only: `cases` doesn't make data). A goal that is a function type has its leading binders introduced (`theorem t: (x: Bool) → P x := cases` is the proof `x => cases`), unless a closer proves it whole.

**What it never does**, each with what to write instead:

| never | instead |
|---|---|
| use a lemma it wasn't given | `cases then byFacts [lemma]`, `cases then t` |
| choose a witness for an `∃` goal | `(witness, cases)` |
| unfold a definition that doesn't compute (opaque, or stuck on a list or number) | `rewrite f.unfold at h then cases`, or split the value first |
| induction, or split a recursive value more than once (`rest` after `xs = [x, ..rest]`) | recursion in the theorem, `match induct` |
| chain implications, or apply a local `∀` | `byFacts` |
| rewrite with an equation that has no variable side | `rewrite h then cases` |
| split anything in a named `cases x, y` beyond what is named and its fields | name it |

**Saying what to split.** `cases x, y then t` splits exactly the values it names, in the order written, and each is classified when its turn comes, not before the first split: `cases shape, connects` splits `shape`, and `connects: Connects shape d`, now an `∨`, after it. Data is split into its constructors (a record into its one), an `∨` into its sides. Each case is closed by the three steps with `t` among the closers, and `t` may name a split value, which stands for what the case says it is (`d` for `False` in the case `d = False`); a hypothesis as written that says a variable is a constructor (`hk: k = C1`) is used as one `cases` added. Where none of that closes a case, a field of a named split (`o` in `edge = Plain o`) is split further, the one the goal is stuck on first, then the other fields the case mentions, never one of a recursive type. Nothing else is split, and there is one try. A name not in scope, or one that is never data or an `∨`, is `E-CASES` at the name (a name whose type mentions another named value waits for it). The first name is on `cases`' own line (a later one may follow a comma at the end of a line), and a name followed by `=`, `:=`, `=>` or `:` starts the next field or item, so `{ left = a => cases a, right = b => cases b }` splits `a` and `b` in their own fields; as an argument, `f cases x` is `f` applied to `cases` and `x`, so a split there is written in brackets. It is the way past `E-CASES-BUDGET` when plain `cases` splits what the proof doesn't need. Examples: `examples/accept/cases-named*.sw`, `examples/reject/cases-named*.sw`.

```
theorem freeReady ∀ (kinds: Text → Tok) (trails: Bool) (first: Text) (edge: Edge)
    (free: Free kinds trails edge):
    Ready kinds trails first edge :=
  cases edge then free first
```

- **A second try.** A `cases` that fails tries once more: the hypotheses that say a stuck value is a constructor, and the parts of hypotheses, are split before the goal's own splits, `arithmetic` is tried before every split, a value of a finite type that an earlier split's equation is still stuck on is split (`(5 <= level tok) = True` splits `tok`), and the budget is 256 cases. A proof the first try gives keeps its term; when both fail, the error is the first try's. `examples/accept/cases-hypotheses-first.sw`, `cases-under-comparison.sw`, `cases-stuck-scrutinee.sw`.
- **Budget.** At most 64 cases, 256 on the second try, and 20 million evaluation steps (a case whose goal and hypotheses written out have over a million parts is too large to split), then `E-CASES-BUDGET`, naming the values it split on and the first case still open. Prove a fact that decides several cases at once and give it as `cases then t`, or split by hand with `match`. When every value it split is a variable of a finite type, a note points to `Finite.check` ([below](#finite-and-finitecheck)). `examples/reject/cases-split-too-large.sw`, `cases-step-budget.sw`.
- **When it fails** it is `E-CASES` for the first case nothing closed: the case is named by its splits as the source writes them (`a = True, (n <= 2) = False`), the notes show that case's hypotheses and goal, and what the goal was stuck on. With `cases then t`, it's `t`'s own error, with a note naming the case. Only a case nothing closes reports `t`'s error: `t` is tried at the start and at every split, and where it fails in a case another step then closes (computing, a split, `arithmetic`), the failure is not an error, even one in an `[auto]` argument that can never be proved there. That attempt is undone whole, its obligations included, so nothing of it is in the proof the kernel checks (`examples/accept/cases-match-auto-hidden-equation-at-leaf.sw`, where `t` fails at the start and closes each case after the split). A `t` that fails everywhere is accepted too when the other steps close every case, and is then not needed. A note says what `cases` left unused and why: a hypothesis that waits for a list (`match` it), a rule (`∀ n => …`, or an implication whose premise doesn't hold: `cases then byFacts`), an `∃` goal (the witness is given, `(w, cases)`); a fact taken from another is shown with where it came from (`held.right`, or `held` opened with its witness `m✝`, which then stands in for `held`, no longer shown); an `↔` goal names the direction that failed. `examples/reject/cases-stuck-fact.sw`, `cases-rule-fact.sw`, `cases-exists-goal.sw`, `cases-opened-fact.sw`, `cases-iff-direction.sw`.
- **In `cases then t`**, a constructor's fields have hygienic names (`record✝`) that a proof can't write, so `match` on the constructor first to name them; `cases then (lemma inner)` doesn't refine `inner` in the lemma's type, so bind it first (`let step := lemma inner`).

`cases` is the truth-table method: its cost is the number of cases, exponential in the number of variables split. Design of the decision closer, binder introduction and the fallback: [decide.md](proposals/decide.md) §6.1. The three ways to prove a statement by computing name what they do: `byDecision` proves a closed decidable proposition by running its decision procedure ([below](#bydecision)); `cases` does finite case analysis; `arithmetic` is the arithmetic procedure. When a case is left open, the last note of `E-CASES` lists what was tried, deciding it as `byDecision` does among them.

#### `byDecision`

`byDecision` (`import Std (byDecision)`) proves a closed proposition with a decision procedure, by running it: `def byDecision [p: Prop] [auto h: p]: p := h`, so it is an `[auto h: P]` argument under a name, and its proof is the one `auto` writes, `d.sound byComputing`, which the kernel runs again (nothing new is trusted). `byComputing` written for a proposition that isn't an equation or `Unit` is `E-TYPE-MISMATCH`; where that proposition has no variables, a note names `byDecision` (with its import, unless the file has it), and where it is the value of a record literal's proof field, a second note says the field can be left out (`examples/reject/by-computing-closed-proposition.sw`). It is Lean's `by decide`:

```
theorem enterIn: Enter ∈ keys := byDecision
theorem small: 2 + 2 < 5 := byDecision
```

A false one is `E-AUTO-FALSE` (`` `Digit0 = Enter ∨ Digit1 = Enter ∨ Void` is false ``; for an equation, a note says what a side computed to where that isn't what is written, `` `problem "2026-13-01"` is `Some "the month is 01 to 12"` ``, cut at 120 characters; for a `Bool` test asked to be `True` and made of parts, notes say which is the false one (within a small allowance of steps: a test costly to compute goes without them, `examples/reject/auto-false-costly.sw`; one asked to be `False` has none, `examples/reject/auto-false-asked-false.sw`), following the definitions it calls: the first false operand of an `&&` chain, and the first item an `all` is false for, so `Http.Header.of "Cache-Control" "no-store"` is told `` the part of it that is false is `name.all (char => Http.Header.tokenChar char.toNat)`, in `Http.Header.fine` `` (the rule as the definition writes it) and `` the first item it is false for is `'C'` ``, `examples/reject/auto-false-part.sw`; and for a check written with `Throw`, `(Throw.toOption (() => read text)).isSome`, the note says what it threw, so `Http.Test.get "health"` is told `the check stops with "the target starts with a slash"`, `examples/reject/auto-false-thrown.sw`); one whose procedure is stuck on a variable is `E-AUTO-STUCK`: split the variable with `cases`, which decides each case the same way, or check every value with `Finite.check` (`examples/accept/by-decision.sw`). Where the goal is about a text put together with a variable in it (`"… '${postcode}'"`, or the same with `++`) and has no other variable the check could be stuck on (`examples/reject/auto-stuck-text-not-why.sw`), the message is `` the text given to `Statement.of` has `postcode` in it, so it can't be checked here ``, and what the check computed to is left out (`examples/reject/auto-stuck-spliced-text.sw`). Procedures are matched against what the goal computes to, and, where that decision is stuck, against the goal as written, its parts too: `Nat.pow 2 (Succ k)` computes to `Nat.pow 2 k * 2`, which `Nat.decPowSuccNotZero` doesn't fit, yet `auto` proves `Nat.pow 2 (Succ k) ≠ 0 ∧ 1 < 2`, and one with a false part is `E-AUTO-FALSE` (`examples/accept/auto-parts-as-written.sw`, `examples/reject/auto-parts-as-written-false.sw`).

#### `auto`, the term

`auto` (`import Std (auto)`) is `byDecision`'s definition under the name for the other job: `def auto [p: Prop] [auto h: p]: p := h`. Where a proof is written out, it gives whatever an `[auto h: P]` parameter would be given: a fact in scope, a check that can be run (`byDecision`'s case), or a short step from the facts. The steps are these, tried in this order, and nothing else: a fact whose type is the goal; a check that computes it, or that a decision procedure in scope (an `instance` of `Decidable`, or `DecEq` for an equation) settles; a part of a fact, as a side of a `∧` (`h: b ≠ 0 ∧ c ≠ 0`, also the facts an `if b != 0 && c != 0` gives its branch) or a test fact read as a proposition (`(b != 0 && c != 0) = True` as `b ≠ 0 ∧ c ≠ 0`), taken apart to depth 8; `d ≠ 0` from a fact `Succ k ≤ d` (`0 < d`, `1 ≤ d`, `2 ≤ d`, …) and `Nat.toInt d ≠ 0` from `d ≠ 0`; for a `decreasing` obligation, `T.size y < T.size (C … xs …)` from `y ∈ xs`; a context that contradicts itself (`e = True` beside `e = False`, constructors that differ); a goal `P ∧ Q` from `P` and `Q`, and an equation of one constructor's applications (`(xs.head, ys.head) = (Some a, Some b)`, a record literal on each side) from its fields' equations, each part found by these same steps one level deeper, at most eight levels, where nothing else proves the goal; and, only in a module that uses `arithmetic` (so that `arithmetic`'s library is loaded), whatever `arithmetic` proves from the facts within a small search. Without that last step `auto` does no arithmetic: `0 < n` from `2 ≤ n`, `a ≤ b` from `a < b`, `a ≠ b` from `a < b`, or `b = a` from `a = b` are `E-AUTO-STUCK` (write them with `arithmetic`, or bring `arithmetic` into the module). It is for a lemma's premise that is an explicit parameter, `Set.sizePopMin candidates candidate others auto`; a record's proof field, `{ first, isHead = auto }`; and a `let`, `let positive: 0 < n := auto`. An ascription says which fact is meant, `(auto: xs.head = Some first)`, and where it is missing or false the error is the `[auto]` parameter's (`E-AUTO-FALSE`, `E-AUTO-STUCK`, `E-AUTO-NONE`). `auto` is not a reserved word: it is a std definition, and the `[auto h: P]` binder and the `auto` in `[auto P]` are read by position, so they sit beside it (`examples/accept/auto-term.sw`, `examples/reject/auto-term-not-found.sw`). `byDecision` stays for closed statements.

#### `Finite` and `Finite.check`

`Finite a` is an interface ([Interfaces](#interfaces)) with two fields, `all: List a`, every value, and `complete: (x: a) → x ∈ all`, the proof that none is missing; the list may repeat a value. The library has instances for `Bool`, `Ordering`, `Option a` and pairs (of finite types) and `Fin n`. A data type or record declared in a program gets one derived when it is declared, if it isn't recursive and every field's type has one (with `[auto fin: Finite a]` for each type parameter its fields use): enumerations, constructors with finite fields (`Arrow (direction: Direction)`), records of them. `Finite.all` lists the constructors in the order they're declared, each with every value of its fields, the first field varying slowest, which is the order the derived `<` puts them in:

```
type DirectionKey =
  | Arrow (direction: Direction)
  | Activate

theorem keys: Finite.all = [Arrow Up, Arrow Down, Arrow Left, Arrow Right, Activate] := byComputing
theorem everyKey ∀ (key: DirectionKey): key ∈ (Finite.all: List DirectionKey) := Finite.complete key
```

A recursive type, a type with a field of a type without an instance (`Nat`, a function, a type), a proof field, or a field whose type depends on an earlier one gets none, and the `E-INSTANCE-NONE` where one is wanted says why (`` it's recursive (the field `left` of `Node` holds a `Tree`) ``, `` the field `n` of `Count` has type `Nat`, which has no `Finite` instance ``). A module's own `instance T.instFinite: Finite T` replaces the derived one. Deriving one costs about 0.5 ms for a four-constructor enumeration and 2 ms for eleven (decide.md, "As built (SW-807)").

`Finite.check` (`import Std (Finite)`) checks a `Bool` statement for every value by computing it: `Finite.check (p: a → Bool) (checked: List.all Finite.all p = True) (x: a): p x = True`, where `checked` is usually `byComputing`. For several variables, make them one value, a record or a pair of finite types:

```
type Ten = { b0: Bool, b1: Bool, …, b9: Bool }
theorem tenBothWays ∀ (t: Ten): sameBothWays t.bits = True := Finite.check (u => sameBothWays u.bits) byComputing t
```

It is the way past `cases`' 64 cases: the proof stays one term however many values there are, and the kernel computes `p` for each. 2^10 values take about 0.1 s, 2^16 about 12 s (`examples/accept/finite-check.sw`, `examples/accept/finite-derive.sw`).

Examples: `examples/accept/cases-bool.sw`, `examples/accept/cases-data.sw`, `examples/accept/cases-binders.sw`, `examples/accept/cases-decision.sw`, `examples/accept/cases-fallback.sw`, `examples/reject/cases-*.sw`.

### `byWalking`

`byWalking [lemmas] then t` proves a statement about effectful code, `R … (() => code) post` in a **walk family** (std's `Parse.Gives`, `Parse.ReadsIn` and `Parse.ReadsAt`, and the two-run `Parse.Follows`, below), by following the code (docs/proposals/proof-walk-step.md; review: docs/reviews/SW-4238-walk-step-review.md). It is a term, like `cases`; `then t` is optional and goes on the same line or the next, indented at least as far. `byWalking` is a reserved word, like `calc` (D3707): no name can be `byWalking`, and the keyword anywhere but where an expression starts is `E-PARSE` (`examples/reject/walk-keyword-*.sw`).

```
theorem givesCapped ∀ (limit: Nat): Parse.Gives Parse.Invariant.any (() => capped limit) (n => n <= limit) :=
  byWalking []

theorem givesCommaList … := byWalking [givesLook] then List.allConsReverse holds current found currentHolds foundHolds
```

The goal's own function is walked through once; from there, at each point of the code:

- **A bind** `let v := c; rest` (or a call in an argument, which the compiler binds first): the lemma for the call `c`, then the family's `@[walk.bind]` lemma, and the walk goes on in `rest`, with `v` and its fact `vFacts` in scope. The names are the program's own (`let first := …` gives `first` and `firstFacts`); a call whose value isn't named gives `nextValue`, `nextValueFacts`. Where what a bind runs isn't one call but code of its own (`let y := f (g ()); rest`, a call in an argument of a call, or an `if` or `match`), and no lemma fits that code as a whole (one in the brackets about `() => f (g ())`, or a hypothesis), it is walked as the bind lemma's first premise, with the post the rest of the code needs, and where it ends, in a call or a value, the walk goes on in `rest`: as for `let x := g (); let y := f x; rest`, `y` and `yFacts` are `f`'s, and the chain is `Parse.givesThen (Parse.givesThen … (x xFacts => … (y yFacts => …))) (y yFacts => yFacts)` (`examples/accept/walk-nested-bind.sw`; one run and two). A family whose bind lemma's last premise isn't `∀ v… => first v… → …` (`Parse.readsAtThen` has a fact about the mark too) stops there instead.
- **A call** chooses its lemma in this order: one in the brackets that fits it; the theorem being proved, at a recursive call of its function; a hypothesis that fits (a parameter's call, `next()` with `nextGives: Parse.Gives inv next holds`); the lemma registered for the function with `@[walk]`, in the walk's own namespace, std, or a namespace it imports. Within a tier, a lemma in the goal's own family comes first, then one in the first premise of a family's bind lemma (`Parse.Reads0`), then one in any other family; two that fit at the same tier and rank are `E-WALK`. A bracket item that doesn't elaborate is reported as it stands. A lemma's premises are leaves (below); its other arguments are what the call fixes, or the one hypothesis that fits. In tail position, a lemma whose post isn't the goal's is weakened with the family's `@[walk.weaken]` lemma, its implication a leaf.
- **An operation performed directly** (`Parse.mark()`) is a call of that operation: its lemma is chosen as above, a registered one being a `@[walk]` lemma about `() => op args` (std's `Parse.givesMark`, `Parse.readsMark`, `Parse.readsAtMarkHere`, `Parse.followsMark`), and code after it (`Parse.mark().left + 1`) is a bind of the operation. A call whose arguments make it compute at once (`downFrom 5 3`, a fuel `Succ here.left`) is still that call, and a lemma whose call doesn't unify with it as a whole fits it by its arguments (`examples/accept/walk-operation.sw`).
- **`unfold f`** in the brackets walks through `f`'s body where it is called, and is never needed for a function with a lemma. A function without one isn't looked into otherwise. Where its value is used, `f`'s body must be one call.
- **A split**: an `if` (on a `Bool` or a decidable proposition) or a `match` the code makes, followed along the compiled case tree: a proof `match branchN: scrutinee with` with the program's names for the fields, the equation `branchN` in scope. At most 64 paths in all; past that it stops and says to give the splitting part a lemma of its own.
- **A value** `x`: the family's `@[walk.done]` lemma, its premise (`post x`) a leaf.
- **A leaf** is closed by `()`, a hypothesis, computing, a pair of closed leaves for `∧`, `arithmetic` (with the parts of the conjunctions and records of proofs in scope), a term in the brackets that is the leaf's goal (`followsTupleEnds inner` for a premise about `tupleEnds inner`; the first that checks, or, where the goal still has an unknown, the only one), a walk of the leaf if it is itself a statement in a family (under its `∀`s: a lemma's premise `∀ count => Parse.Follows … (() => ends count) …` is walked to the call's lemma; taken only if it finishes with nothing left waiting, and never a statement about the same functions as one being walked further out, which is `E-WALK` if `t` doesn't close the leaf), or `t`; a leaf with an unknown the rest of the chain fixes waits for it.

**Two runs.** A family whose relation has two thunks, `Parse.Follows same alike (() => first) (() => second)` ("whenever the first run succeeds, the second does, with alike values"), is walked in **lockstep**: both runs' code at once, each computed on alone as far as it goes, then:

- a bind in each: one lemma for the pair of calls (`followsBump` for `bump()` and `bump()`; a two-run lemma is registered under both functions), then the family's bind lemma (`Parse.followsThen`), the values named `v` and `vTwin` and their fact `vFacts`. Where the fact says the two values are equal (`Same v vTwin`, `v = vTwin`) and the rest of the code uses them, the walk writes `rewrite <- vFacts then …` (`rewrite vFacts then …` for a fact `vTwin = v`), so that from there both runs have `v`;
- a split in each on the same value (after that rewrite, a `match` or `if` on `v`): one split, for both runs;
- a split in either on a value of a type with one constructor (a pair): that run's split alone;
- a value in each: `Parse.followsDone`, its premise `alike x xTwin` a leaf; a call in each: the pair's lemma, weakened with `Parse.followsWeaken` if its relation isn't the goal's.

Anything else is a place where the two runs differ in shape (a bind in one, a value in the other; splits on two different values), and the walk stops there with `E-WALK`, showing both runs' code: it never guesses how they line up. A lemma that leaves the second run open (`followsFail modes what second`: a run that fails is followed by any) fits whatever the second run does.

```
theorem followsCollect ∀ [alike: a → b → Prop] (next: () → {Parse Nat} a) (nextTwin: () → {Parse Nat} b)
    (nexts: Parse.Follows SameNat alike next nextTwin)
    (fuel: Nat) (found: List a) (foundTwin: List b) (founds: List.All2 alike found foundTwin):
    Parse.Follows SameNat (List.All2 alike) (() => collect fuel next found) (() => collect fuel nextTwin foundTwin) :=
  byWalking []
```

What it stops on is `E-WALK`, naming the call or leaf and the place (`in commaList, Succ more, Some kind, True`), with the goal there: a call with no lemma, a leaf nothing closes, code it doesn't follow (a `handle`, a `translate`, effect-polymorphic code with a bare row `{e}`, a `match` on numbers), the path cap. A second `@[walk]` lemma for the same function and family is `E-WALK-LEMMA`, as is a two-run lemma whose pair of functions overlaps another's (a run left open, a variable, fits every function: `(fail, any)` and `(fail, bump)`; the error names both lemmas), and so is a family's second `@[walk.done]` or `@[walk.weaken]` lemma, or a second `@[walk.bind]` lemma with the same first premise's relation: a family has one of each, so the walk never chooses between two.

`stitchwort check --expand-walk FILE` (or a project's namespaces) replaces each walk with the chain of lemmas it stands for, writing the files back, and prints the lemma used at each call; with `--stdout` it prints the expanded text instead and leaves the files unchanged, putting the lemma trace on standard error. A walk that stops is written as far as it got, with `?` where it stopped. Expand a walk to prove leaves that need different proofs. The walk adds nothing to the kernel: the chain is checked as written. Families are declared, not built in: a relation `R … (() => code) post` with `@[walk.bind]` on its lemma for `() => j (p())` (its first premise a statement about `p`, its last a `∀` over each value `v` with a statement about `j v`; a last premise with no `∀` is `E-WALK-LEMMA`), `@[walk.done]` on its lemma for `() => x`, and `@[walk.weaken]` on its lemma for another post; nothing in the walk names `Parse`. A family has one thunk or two; a two-run family's bind lemma has two thunks in its first premise (`p`, `q`) and its last premise is a `∀` over both values. Examples: `examples/accept/walk.sw`, `examples/accept/walk-two-run*.sw`, `examples/reject/walk-*.sw`.

### `byFacts`

`byFacts`, `byFacts [t1, t2]` and `byFacts [t1, t2] then t` prove a proposition from the facts in scope and the terms listed, or fail; never a partial result (docs/proposals/closer.md, stage 1, as amended by docs/reviews/SW-4483-byfacts-in-context.md). It is a term, like `cases`; the brackets are optional, and `then t` goes on the same line or the next, indented at least as far. In an argument, bracket it: `Both (byFacts) h`. `byFacts` is a reserved word, like `byWalking`: no name can be `byFacts` (`examples/reject/facts-keyword-name.sw`).

```
theorem chained ∀ (a b c d: Prop) (f: a → b) (g: b → c) (k: c → d) (x: a): d := byFacts
theorem applyToPart ∀ (a b c: Prop) (h: a ∧ b) (f: a → c): c ∧ b := byFacts
theorem viaMiddle ∀ (x y z: Nat) (h: x < y ∧ y < z): x < z := byFacts [lessTrans]
```

It works in two phases.

- **Phase 1, never undone.** The goal's `→` and `∀` are introduced. Every fact is taken apart: an `∧` into its sides, a test fact into what it reads as (`(a && b && c) = True` into `a = True`, `b = True`, `c = True`; each part read again by its test as written, so a side `c == d` of a `&&` on `Char` gives `c = d`, not the equation of the codes it computes to, `examples/accept/readings-char-equation.sw`), a record of proofs into its fields, an `∃` into a witness and its fact, and an equation between the same constructor (`Some x = Some y`) into its fields' equations. The goal is split into its parts: an `∧`, `(a && b) = True` and a record of proofs. A part that computes, that a fact is (an equation either way round), or that two facts refute, is closed. The refutations found are: two constructors that differ (`Some x = None`), `e = True` beside `e = False`, a fact of type `Void`, and `¬a` beside `a`; not two values for one variable (`n = 2` beside `n = 3`) or comparisons that contradict (`n < 3` beside `5 ≤ n`), which are `arithmetic`'s. A fact is taken apart to the end, however long (a `&&` of twenty tests gives twenty parts), up to 1,000 parts in all.
- **Phase 2, a bounded search, on each part left.** A fact or a listed term whose conclusion has the part's head is applied, and each of its premises proved the same way, three deep. Local `∀` facts and implications count as facts. A lemma's unknowns are fixed only by unifying its conclusion with the part, or a premise with a fact in scope (`lessTrans`'s middle `b` is fixed by `h.left: x < y`); one still unknown fails the lemma: nothing is guessed. Where several facts fit a premise, each is tried, nearest (most recently bound) first, until the other premises are proved too; so whether it succeeds doesn't depend on the order of the hypotheses, only which term it finds. A premise that is the part it is being proved for, or one further out, is never tried (`g x → g x` loops end there). An `∃` part is closed by `Witness w p` only where a fact fixes `w`, each such fact tried in turn. A `Nat` or `Int` part may be closed by `arithmetic`. Then an equation in scope with a variable on one side replaces that variable in the part and the facts (the right side, when both are), and the part is tried again, the substitution kept only if that closes it; there is no other rewriting, and no congruence closure. Each branch of the search may substitute 16 variables, given back when the branch fails. A call tries at most 200 applications, contradiction checks and `arithmetic` calls in all, a part that failed is not tried again under the same facts, and contradiction is looked for once per set of facts. The limit is a count, not a time: an attempt costs more with more facts in scope (a failure among 120 facts and seven `g x → g x` loops takes about 5 ms). `check --timings` lists the attempts each declaration's calls used, nearest the limit first.

It never splits data or an `∨` (write `cases then byFacts`), rewrites with lemmas (`rewrite repeatedly [..] then byFacts`), unfolds to search, or uses a lemma that isn't in scope or listed. The brackets take terms, not `rules` sets. A listed term that no part used is `L-FACTS-UNUSED`.

Against a type of data (`def pick (n: Nat): Nat := byFacts [n]`) it is `E-FACTS` before it looks, since a search there would return whichever value fitted first (`examples/reject/facts-data-goal.sw`). When it fails, `E-FACTS` shows each part left open, with the facts and listed terms whose conclusions have its head, nearest first, and says when the attempt limit stopped it (`examples/reject/facts-*.sw`). `then t` is tried on each part the search leaves open, as written, before any substitution, so `byFacts then ?` shows them as goals (`examples/goals/facts-then-goal.sw`, `facts-then-substituted.sw`). Terms in the brackets are elaborated where `byFacts` is, before the goal's own `∀`s are introduced, so they can't name what those bind. `E-FACTS` also names, for each nearest fact, its premise that nothing closed, and says when the attempt, substitution or part limit stopped the search.

`stitchwort check --expand-facts FILE` (or a project's namespaces) replaces each `byFacts` with the term it found, as a person writes it (`imp h.left`, `step 1 (step 0 base)`, `match h with | Witness n nFact => Witness n nFact.right`), writing the files back; `--stdout` prints the text instead. A `byFacts` that used a constructor equation's field is left as it is, as is one checked more than once (under `cases then`) that found a different term in some check: each is listed, `FILE:LINE: not expanded: why` (`examples/accept/facts-cases-then.sw`). The term adds nothing to the kernel: it is the facts' parts, `Exists.elim`, `J` for each substitution, and applications. Examples: `examples/accept/facts-probes.sw`, `examples/accept/facts-forms.sw`.

### Numbers

A non-negative numeric literal is a `Nat` or an `Int`, depending on what's expected (`Nat` if nothing says; a `Fin n` too, where one is expected, [below](#fin-literals), a `Rat` ([below](#rat-literals)), a `SafeNat` or `SafeInt`, checked to be within 2^53 - 1, [Numbers in an `export`](#numbers-in-an-export), and any other type with a `CommutativeRing` instance, such as `Mod n`, [below](#ring-literals)); a negative literal such as `-5` is an `Int` (or a `Float`, a `Rat` or a ring where one is expected), and `-0` is `0`. A `-` glued to a numeral is part of it, so a method call applies to the negative number: `-5.natAbs` is `(-5).natAbs` ([Expressions](#expressions)). An arithmetic expression or comparison has one number type for all its operands, chosen by the first of these that applies: the expected type; an operand with no literal in it (when there's a prefix minus, only an `Int` or a `Float` one, or one of another type with a `Neg` instance); when there's a prefix minus, an operand with a literal inside whose type is `Float`, or isn't a number and has a `Neg` instance (`-(at 1 2)` is `Neg.neg` on what `at` returns, and `-(Float.ofInt 5)` is a `Float`, though `-(id 4)` is still an `Int`; D3943, `examples/accept/operators-neg-call.sw`); a prefix minus (which makes it `Int`, unless there is a decimal or exponent literal in it); any other operand; else, by the end of the declaration, `Rat` if there is a decimal or exponent literal in it and `Nat` if not (D732, D4004). So `3 - 5 = -2` is on `Int`, `x + 1` follows `x`, `r + 0.5` is a `Rat` when `r` is one and `t + 0.5` a `Float` when `t` is one, and `-1 + 0.5` alone is the `Rat` -1/2. An operand of a `new` type declared `with arithmetic` makes the parts quantities or plain numbers instead ([New types](#new-types)). A literal whose type nothing says yet waits for the rest of the declaration, and is a `Nat` only if nothing says otherwise by its end (D2013, D2084; docs/proposals/postponement.md, stage 4): `let m := 3 - 5` followed by `m + i` with `i: Int` makes `m` an `Int` (`-2`), as in Lean and Haskell (`examples/accept/int-binding-nat.sw`). A decimal or exponent literal waits the same way, and is a `Rat`, exactly the number written, if nothing says otherwise by the end (D4004; docs/proposals/rat-default-decimals.md §4): `let h := 0.5` followed by `r + h` with `r: Rat` makes `h` a `Rat`, and followed by `Float.sqrt h` a `Float`. Anything `Float` in sight (an annotation, a parameter or field type, a `Float` operand or function) makes it a `Float`; with nothing, `0.1 + 0.2 == 0.3` holds, and a test about doubles says `(0.1 + 0.2: Float)`. An exponent is no exception: `1e-3` with nothing saying is the `Rat` 1/1000. An operator doesn't steer the default: `5.5 % 2.0` with nothing saying is an error (`Rat` has no `%`), whose note says to write `(5.5: Float)`. The decimal's default is tried before `Nat`'s, so in `let a := 1; let b := 0.5; a + b` both are `Rat`s. A method on a decimal literal (`(2.5).den`) is looked up on `Rat`, as one on a numeral is on `Nat`; write `(2.5: Float).bits` for `Float`'s.

There is no implicit conversion between `Nat` and `Int`: use `n.toInt`, `Int.toNat` (negatives become 0) or `Int.toNatChecked`.

`+`, `-`, `*`, `<` and `<=` work on any type with the instance they need ([Interfaces](#interfaces); docs/proposals/interfaces.md §5.13, docs/proposals/subtraction.md): `x + y` is `Add.add x y`, `x - y` is `Sub.sub x y`, `-x` is `Neg.neg x`, `x * y` is `Mul.mul x y`, and `x < y` and `x <= y` are `Ord`'s `lessThan` and `lessEq`, with the dictionary found as for any `auto` argument, so a dictionary in scope is used (`[auto ord: Ord Nat]` makes `<` on `Nat` its order). On `Nat` and `Int` with no other dictionary in scope that's the library's instances, whose fields are the built-in operations, and the term is the operation itself (`Nat.add x y`, `Nat.sub x y`, `Int.sub x y`, `Int.neg x`), as it always was. `if x < y` decides with the decider in the same dictionary (`Ord.decLessThan`), also through a definition that unfolds to it. The operand type is chosen as above; an expression with `/` is still on `Nat`, `Int`, `Float` or `Rat` only, and one with `%` on `Nat`, `Int` or `Float` (`examples/reject/operators-numeric-only.sw`), and so are literals, negative ones included, except at `Rat` ([below](#rat-literals)) and at a type with a `CommutativeRing` instance ([below](#ring-literals)): generic code over `Add` or `Mul` alone writes `Add.zero` and `Mul.one` (`E-TYPE-MISMATCH` otherwise, with a note). An expression with `-` whose type nothing decides is on numbers too, as before. A prefix minus takes its type from what is expected or from an operand: an `Int` or `Float` operand, or one of another type that has a `Neg` instance (`-step` and `here + -step` are `Step`s); with neither it makes the expression an `Int`, so `-n` on a `Nat` is still an error (`Nat` has no `Neg`), and `-5` is an `Int`. A type without the instance an operator needs is `E-TYPE-MISMATCH` with a note naming it ("on other types `-` is `Sub.sub`, and there's no `Sub` instance for `Point` here", `examples/reject/operators-no-sub-instance.sw`; "on other types prefix `-` is `Neg.neg`, and there's no `Neg` instance for `Point` here", `examples/reject/operators-no-neg-instance.sw`), or `E-INSTANCE-NONE` where the type is only known later (`+` on `Bool`, `<` on functions).

A literal argument of a generic function takes its type from the expected result when that is known: with `i: Int`, `chooseFirst 5 i` checked against `Int` works, because the result type is used before the arguments are checked ([syntax-conveniences.md](proposals/syntax-conveniences.md) section 7). The same holds for a constructor of a generic type whose arguments have number literals (`Point 1 "p" 10` of `Mark i n`): the expected type, through an alias too, gives the constructor's parameters before its arguments are checked. Where nothing is expected but a sibling operand has the type (`[Point 1 "p" 10, m]`, `pair (Point 1 "p" 10) m`, `if b then Point 1 "p" 10 else m`, `Point 1 "p" 10 == m`, with `m: Mark Int Nat`), such a constructor is checked after the others, so its literals aren't defaulted to `Nat` first; the terms and the order things run in don't change (`examples/accept/generic-constructor-literals.sw`). Where nothing says what the result is, such as `let v := chooseFirst 5 i`, the `5` waits, and `i` makes it an `Int`. Design: [integers.md](proposals/integers.md); examples: `examples/accept/int-literals.sw`, `examples/accept/int-choose-first.sw`, `examples/accept/expected-types.sw`.

#### `Fin` literals

A numeral checked against `Fin n` (`import Std (Fin)`), where n computes to a number, is the position it names, with its bound checked by computing `k < n` (D1073, [fin-literals.md](proposals/fin-literals.md); `examples/accept/fin-literals.sw`):

```
import Std (Fin, List)

def digits: List (Fin 10) := [2, 7, 5, 7, 3]
def last: Fin (2 * 5) := 9                     -- n need only compute to a number
theorem two: (2: Fin 5) = FSucc (FSucc FZero) := byComputing
test "beside a Fin" := digits.all (d => d < 9)
```

The term is `Fin.ofNatLt n k byComputing`, which reduces to `FSucc`s around `FZero`. A numeral at or above n (`def x: Fin 5 := 7`: "7 isn't below 5, so it can't be a `Fin 5`") or a negative one is `E-FIN-LITERAL`, and so is one whose n isn't a known number (`Fin n` for a variable n: build it with `Fin.ofNatLt`, giving the proof; `Fin.toNat 3`, where nothing says what n is: annotate, `(3: Fin 10)`). Only an expected `Fin` makes a numeral one: a literal with nothing expected is still a `Nat`, and arithmetic is never on `Fin` (it has no `Add`; use [`Mod n`](#interfaces) for numbers that wrap). In a comparison or `==` beside a `Fin`, the numeral takes that type, as any operand does. Number patterns on a `Fin` are under [Declarations](#declarations).

#### Ring literals

Where a type other than `Nat`, `Int`, `Float` and `Rat` is expected that has a `CommutativeRing` instance (`Mod n`, or a program's own ring), a numeral `k` is the instance's `ofNat k`, and `-k` is its `Neg` negation of that, as prefix `-` builds (D4002; [rat-literals.md](proposals/rat-literals.md) §3; `examples/accept/ring-literals.sw`). The interface's laws `ofNatZero` and `ofNatSucc` pin `ofNat k` down as `1 + 1 + … + 1`, so a numeral is always that number, and `algebra` reads it as one. The type picks the numeral, never the reverse: a numeral with nothing saying its type is still a `Nat`, and only the expected type, a parameter's or another operand's (`x * 2 + 1` with `x: Mod 7`), makes it a ring's. At `Mod n` the term is `Mod.ofNat k`, wrapped: `(3: Mod 7)`, `(-1: Mod 7)` is 6, and `(150: Mod 100)` is `50`, which the hint `numeral-wraps` (`L-NUMERAL-WRAPS`) points out for a numeral at or past a known `n`. Generic code over `[auto ring: CommutativeRing a]` writes `2 * x` (the term is `CommutativeRing.ofNat 2`). A ring's numerals bring no `/` or `%`: those stay on the number types (`examples/reject/ring-literal-division.sw`). `Nat`, `Int`, `Float`, `Rat`, `Fin n`, `SafeNat`, `SafeInt` and `new` types `with literals` keep their own rules, which come first.

#### `Rat` literals

Where a `Rat` is expected (`import Std (Rat)`, [Rat](#interfaces)), numerals, decimals and `/` are exact (D4000, D4001, D4003; [rat-literals.md](proposals/rat-literals.md); `examples/accept/rat-literals.sw`). "Expected" is as for `Int`: an annotation, a parameter's type, or another operand of the arithmetic. A decimal with nothing saying its type is a `Rat` too (D4004), so a file with a decimal literal loads `Std.Rat` as well as `Std.Float`, with no import needed for the literal.

- A numeral `k` is `Rat.ofNat k`, and `-k` is `Rat.neg (Rat.ofNat k)`, so `algebra` reads them as the ring's numbers: `x + 1`, `2 * x - 3`, `x < 0`, `([1, -2, 3]: List Rat)`.
- A decimal or exponent literal is that fraction exactly, read from its digits and never through a double: `0.75` is 3/4, `0.1` is 1/10, `1e-3` is 1/1000, `2.50` is 5/2, so `(0.1 + 0.2: Rat) == 0.3` holds (at `Float` it doesn't). A whole one (`2.0`, `1e3`) is the numeral's term; any other is the record in lowest terms, checked by computing. None is refused for size the way `1e400` is at `Float`; an exponent past 100,000 is a resource error rather than a long computation, never rounded.
- In arithmetic with a decimal, the decimal waits for the operands, as a numeral does: one whose type is `Rat` makes the whole expression a `Rat` (`r + 0.5`, `f 1 == 1.5`), one whose type is `Float` a `Float`.
- `/` on `Rat` is `Rat.div`: exact, and dividing by 0 gives 0, as for `Nat` and `Int` (D3999). There is no fraction syntax: `1 / 2` where a `Rat` is expected is a half, and `(1 / 2: Rat)` where nothing says the type, since there `1 / 2` is a `Nat` division (0). `%` on `Rat` is an error: there is no remainder.
- Goals, hovers and error messages show a closed `Rat` as `Rat.toText` does (`0.75`, `-0.5`, `1/3`, `5`), `Rat.div x y` as `x / y`, `Rat.ofNat k` as `k` and `Rat.add`, `sub`, `mul` and `neg` as operators. An expression with a variable in it is shown as written, and a `Float` `0.5` looks the same: the hover on its type tells them apart.
- A literal in a `let` with no type waits for the rest of the declaration: `let h := 0.5` followed by `r + h` with `r: Rat` makes `h` a `Rat`. With nothing in the declaration saying the type, a numeral is a `Nat` and a decimal a `Rat`.
- A `Rat` never mixes with a `Nat`, `Int` or `Float` operand; the error's note names `n.toRat` for a `Nat` or `Int`. A decimal beside a `Nat` or `Int` operand (`n + 0.5`) is a mismatch whose note names both ways out, `n.toRat` and `Float.ofNat n`.

```
import Std (Rat)

def half: Rat := 1 / 2
def plusHalf (r: Rat): Rat := r + 0.5
theorem tenths: 0.1 + 0.2 = 0.3 := byComputing        -- a decimal with no type is a `Rat`
test "fractions" := (1 / 2 + 1 / 3: Rat) == 5 / 6
```

#### `Float`

`Float` (`import Std (Float)`, `std/Float/Float.sw`) is a 64-bit IEEE 754 double, the JS `number`: a Rust `f64` and a JS `number` at run time, and in the logic the record of its 64 bits, `{ bits: Nat, valid: Float.isValid bits = True }`, with one NaN. Design: [float.md](proposals/float.md) (stages 1a and 1b are built; `sqrt` and `Float.ofText` are later).

```
import Std (Float)

def shift (t: Float) (by: Float): Float := t + by    -- IEEE addition, rounded
theorem tenths: (0.1 + 0.2: Float) = 0.30000000000000004 := byComputing
test "zeros" := ((0.0: Float) == -0.0) = False         -- `==` is the same double
test "ieee" := Float.ieeeEq 0.0 (-0.0) = True           -- JS's `===`
test "order" := (-0.0: Float) < 0.0                    -- `<` is the total order
test "js <" := Float.ieeeLt (-0.0) 0.0 = False          -- JS's `<`
test "round" := Float.round (-2.5) = -2.0               -- JS's `Math.round`
test "sqrt" := Float.sqrt 4.0 = 2.0                     -- JS's `Math.sqrt`, correctly rounded
test "min" := Float.min 0.0 (-0.0) = -0.0               -- JS's `Math.min`
```

- **Literals.** `1.5`, `80281.87`, `1e3`, `1.5e-7`, `2.0E21`: a digit on both sides of `.`, an exponent `e`/`E` with an optional sign. Such a literal is a `Float` only where something says so (an annotation, a parameter or field type, a `Float` operand); with nothing saying, it is an exact `Rat` ([Numbers](#numbers)), so a statement made only of literals says `Float` once: `(0.1 + 0.2: Float)`, `(80281.87: Float).bits`. At `Float` the value is the decimal correctly rounded to the nearest double; `0.10`, `0.1` and `1e-1` are the same double. A literal that would be an infinity (`1e400`) or isn't zero but rounds to zero (`1e-400`) is `E-FLOAT-LITERAL`. A whole literal at `Float` is exact or refused: `9007199254740993` isn't a double (`E-FLOAT-LITERAL`, naming the two nearest), so write one of those or `9007199254740993.0`. A number right after a `.` is never a decimal literal, so `xs.0.1` is `xs` `.` `0` `.` `1` (and an error: there are no numeric projections).
- **The operand type.** A decimal literal with nothing else saying its type makes the expression a `Rat` by the end of the declaration, and a prefix minus doesn't make it an `Int`: `(-1 + 0.5: Float)` is `-0.5`. A `Float` operand makes it a `Float` at once: with `t: Float`, `t + -1` and `-t` are `Float`s. A whole literal in a `Float` expression is a `Float`, and `-k` is `Float.neg k`, so `-0` at `Float` is `-0.0`. `Float` doesn't mix with `Nat` or `Int` (`E-TYPE-MISMATCH`).
- **Arithmetic.** `+ - * / %` are the IEEE operations in the order written, so `(a + b) + c` and `a + (b + c)` can differ; they aren't `Add`'s and `Mul`'s (doubles break their laws). `/` and `%` need no proof that the divisor isn't zero: `1.0 / 0.0` is `Float.infinity`, `0.0 / 0.0` is `Float.nan`, and `%` is JS's (the remainder of truncating division, with the dividend's sign: `-5.5 % 2.0` is `-1.5`). The checker computes them on known doubles, so `byComputing` proves `(0.1 + 0.2: Float) = 0.30000000000000004`, and a goal shows a double as its literal. Goals and messages print `Float.add x y` as `x + y` (and `-`, `*`, `/` likewise); a sum of unknown doubles stays a call, never `Float.Model` bit arithmetic (SW-1763).
- **Rounding.** `Float.floor`, `Float.ceil`, `Float.trunc` and `Float.round` are JS's `Math.*`. `round` is `Math.round` exactly: a half goes towards +infinity (`round (-2.5)` is `-2.0`, `round 2.5` is `3.0`), a zero result keeps the sign (`round (-0.4)` is `-0.0`), and `round 0.49999999999999994` is `0.0`. `Float.abs`, `Float.isNaN` and `Float.isFinite` (neither infinite nor the NaN) are as JS's. `Float.min` and `Float.max` are JS's `Math.min` and `Math.max` of two: the NaN if either is, otherwise the total order's least or greatest, so `Float.min 0.0 (-0.0)` is `-0.0` (`Ord.min` and `Ord.max` put the NaN above everything instead).
- **Square root.** `Float.sqrt x` is IEEE 754's correctly rounded square root, so JS's `Math.sqrt` gives the same bits in every engine: `sqrt 2.0` is `1.4142135623730951`, `sqrt (-0.0)` is `-0.0`, `sqrt Float.infinity` is `Float.infinity`, and a negative number or the NaN gives the NaN. The checker computes it through `Float.Model.sqrtBits` (an exact integer square root, rounded once); a run uses the machine's. The other `Math` functions (`exp`, `log`, `cos`, …) aren't in std: the engines only approximate them (docs/proposals/float-transcendentals.md).
- **Conversions.** `Float.ofInt i` and `Float.ofNat n` are the nearest double, ties to even, or an infinity beyond the largest (JS's `Number(n)` of a `bigint`). `Float.toInt x` is an `Option Int`: `Some` of the integer the double is when it's whole, of any size (`Float.toInt 1e100` is the integer 1e100's bits stand for, not 10^100), else `None` (a fraction, the infinities, the NaN); both zeros are `Some 0`. `Float.toSafeInt` and `Float.toSafeNat` check the safe range too; `SafeInt.toFloat` and `SafeNat.toFloat` are exact. There's no implicit conversion: `t + i` with `i: Int` is `E-TYPE-MISMATCH`, with a note naming `Float.ofInt`.
- **Equality.** `==` and `=` are "the same double", JS's `Object.is`: `0.0` and `-0.0` differ, and `Float.nan == Float.nan`. JS's `===` is `Float.ieeeEq`, where the NaN isn't equal to itself and `0.0` equals `-0.0`; port `a === b` as `Float.ieeeEq a b`.
- **Order.** `<`, `<=`, `List.sort`, `Map Float`, `Set Float` and derived orders use `Ord Float`, IEEE 754's total order: `-infinity < … < -0.0 < 0.0 < … < infinity < Float.nan`, with all of `Ord`'s laws (`Float.compare` is its comparison). JS's `<` and `<=` are `Float.ieeeLt` and `Float.ieeeLe` (`Bool`s, false with a NaN, the zeros equal). Port `a < b` as `Float.ieeeLt a b`, `a > b` as `Float.ieeeLt b a`, `a >= b` as `Float.ieeeLe b a` (not `!(Float.ieeeLt a b)`, which differs on a NaN); when `a` and `b` are calls rather than values, bind them in order first (`let l := left()`, `let r := right()`, then `Float.ieeeLt r l`), as JS evaluates the left operand first. A sort by the total order can put equal JS keys in another order (`-0` before `0`); a port keeps the original comparator with `List.sortBy`, which is stable.
- **Printing.** `${t}` and `Float.toText` are JS's `String(t)`: `0.30000000000000004`, `1e+21`, `1e-7`, `NaN`, `-Infinity`, and `0` for both zeros. Only the runtimes compute it (Node's `String`, and the same digits in the Rust runtime and the reference evaluator): the checker doesn't, so a `test` that inspects the text of a double, or anything computed from it, doesn't reduce while checking; test printing with `stitchwort run`. `Show Float`'s `toSource` (what lists and records print their elements with) reads back as the same double: `1.5`, `3.0`, `-0.0`, `Float.nan`, `Float.infinity`, `-Float.infinity` (the last four computed by the checker too).

Examples: `examples/accept/float-literals.sw`, `examples/accept/float-operations.sw`, `examples/reject/float-*.sw`, `examples/extract/floats.sw`, `examples/extract/float-times.sw`.
