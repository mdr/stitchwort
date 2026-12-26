# Stitchwort: a guide for an AI agent writing it

This is the guide `stitchwort agent-guide` prints. It is built into the
compiler, so it describes the version you have. Read it once before writing
Stitchwort; it is short on purpose. Anything it doesn't cover, the compiler
tells you: every diagnostic starts with a code, and `stitchwort explain CODE`
says what it means.

Stitchwort is a functional language with proofs: a function is a program,
and a theorem about it is checked by the same compiler. Write the program,
state what it should satisfy, and prove it. A `test` runs at run time; a
`theorem` is proved for every input.

## 1. Rules that save the most time

1. **Run `stitchwort check` after every few lines.** It is quick when most of
   the project is unchanged. Don't write a whole file and check once.
2. **Read the first diagnostic first, and its fix.** Most diagnostics carry a
   `Note:` or a suggested fix, often the exact text to write. Fix the first
   error before the rest: later ones are often its consequence. If the code
   is unfamiliar, `stitchwort explain CODE`.
3. **Never weaken a statement to get a proof through.** Don't change the
   conclusion, add a hypothesis, or narrow a type, to make a proof go. If a
   hypothesis really is needed, say so to the person you work for, with why
   the statement is false without it. A statement that is false is a bug in
   the program or the statement: search for a counterexample before spending
   time on a proof (`check --counterexamples`).
4. **Prove against a specification written in the problem's own words**,
   kept apart from the program. A spec copied from the program proves
   nothing.
5. **No `opaque`, `assume`, or open `?` left behind.** An unfinished `?` is a
   warning, and `check` still succeeds; `stitchwort audit` fails on it.
   Finish with `stitchwort audit` on what you touched and read every line.
6. **"Tested" and "no counterexample found" are not "proved".** Say which you
   did.
7. **Don't guess names.** Search the library first: `stitchwort search` finds
   a lemma by the shape of its statement, `stitchwort doc NAME` shows a
   declaration with its examples. An unknown name is `E-UNKNOWN-NAME`, which
   often says which `import` is missing.

## 2. The language in a page

A project is a folder with `stitchwort.yaml` (`sources: [src]`) and files
under `src/`. Each file starts with `namespace Shop.Cart`, and the file
`src/Shop/Cart.sw` holds that namespace. From the project's folder:
`stitchwort check Shop.Cart` (a namespace and all under it), `stitchwort test
Shop.Cart`, `stitchwort run src/Shop/Main.sw`. Layout: a declaration starts at
column 0, and indented lines continue it. No tabs. Comments are `--`; docs
are `--|` lines directly above a declaration.

```sw
import Std (List)

type Shape =
  | Circle (radius: Nat)
  | Rect (width: Nat) (height: Nat)

type Pt = { x: Nat, y: Nat }

def Shape.area: Shape → Nat
  | Circle r => 3 * r * r
  | Rect w h => w * h

def Pt.sum (p: Pt): Nat := p.x + p.y

def head [a: Type] (xs: List a) (d: a): a :=
  match xs with
    | [x, ..rest] => x
    | [] => d

test "area" := (Rect 2 3).area == 6
```

- **Names.** Variables and functions `lowerCamel`; types, constructors and
  namespaces `UpperCamel`. ASCII only in names. `x: T` has no space before
  the colon; `:=` has a space on both sides. A call with no arguments is
  `f()`, with no space: `f x()` is `f (x())`.
- **Methods.** `xs.map f` is `List.map xs f`: dot notation puts the value as
  the first argument of the function in its type's namespace. Chain forward
  with dots and pipes (`xs.map .score |> .sum`) rather than nested brackets.
- **Lists** are written and matched with brackets: `[1, 2]`, `[x, ..xs]`,
  `[]`. Not `Cons x xs`, except where `Cons` is passed as a function.
- **Propositions use operators:** `a ∧ b`, `a ∨ b`, `¬p`, `a ↔ b`, `x ≠ y`,
  `∀ (x: Nat) => p`, `∃ (x: Nat) => p`. Not `And a b`, `Or`, `Not`, `Iff`.
  They are the same terms. Each has an ASCII spelling: `&&`, `||`, `!`,
  `<->`, `!=`, `forall`, `exists`, and the two mix freely. A `Bool` where a
  proposition is expected means `b = True`, so state a test's fact bare:
  `(h: xs.any p)`.
- **Abilities** (effects) are written in braces before the result, without
  extra brackets: `def load (path: Text): {IO} Text`, `{Fail} List Nat`. A
  function that performs nothing has no braces. `main` is `def main(): {IO}
  () := …`.
- **Lambdas:** `n => n + 1` and `(n: Nat) => n + 1`. There is no `\n =>`.
  A lambda that only matches is written as its alternatives:
  `xs.filter (matches | [_, 'x', .._])`, `lines.filterMap (match some |
  Corrupted c => c)`, and `ops.any (match | Add => a | Mul => b)`. `match
  some` keeps what matches (a `filterMap` function), `matches` gives a
  `Bool`, `match` is total.
- **Composition:** `g ∘ f` is `g` after `f`; `f >> g` is the same term in run
  order. `xs.map (show ∘ score)`, `lines.map (parse >> validate)`. Applying a
  composite needs brackets: `(g ∘ f) x`.
- **Pairs and records.** `(a, b)` is a pair with `.fst` and `.snd`; a record
  `{ x = 1, y = 2 }` has fields read as `p.x`; update with `{ p | x = 5 }`.
- **Let and sequences.** In a block, each line at the block's column is a
  statement; `let x := e` binds for the lines after it, `let x <- e` binds
  what an `Option` or `Result` holds, and the last line is the result. A line
  that performs nothing and whose value is dropped warns (`W-NO-EFFECT`):
  usually a function missing its argument.
- **Imports.** `import Std (Nat)` brings std's theorems about `Nat` into
  scope (`Nat.modLt`). Without it a theorem of std is `E-UNKNOWN-NAME`.
  `import Shop.Types (Item, mkItem)` across your own files.
- **Declarations.** `def`, `theorem`, `type`, `interface`, `instance`, `test
  "name" := e`. A theorem is `theorem name ∀ (xs: List Nat): P xs := proof`
  or `theorem name (xs: List Nat): P xs := proof`. `byComputing` proves `a =
  b` when both sides compute to the same value; `rfl` doesn't exist.
- **Not to write:** `λ`, `⇒`, `⊆`, `∪` and other symbols outside the fixed
  set of operators (the error says what to write). Tabs. Non-ASCII letters
  in names.

## 3. How to prove

State first, prove after. The loop:

1. **Write the theorem with `?` as its proof, then `stitchwort check`.** It
   prints the goal, and the names and hypotheses in scope, at the `?`:

   ```text
   [GOAL] Goal: in `lengthAppend`
      ╰── ys: List Nat
          x: Nat
          rest: List Nat
          ⊢ Succ (List.length (List.append rest ys)) = List.length rest + List.length ys + 1
   ```

   A declaration with a `?` is unfinished, not wrong: later declarations can
   use it by its type, so you can state lemmas with `?`, use them, and prove
   them afterwards.
2. **Look for a counterexample first** if you're unsure the statement is
   true: `stitchwort check --counterexamples --verbose NAMESPACE`. A `✗` means
   the statement is false: fix the statement or the program, not the proof.
   `!` means the hypotheses held in no case (the theorem may be vacuous).
3. **Ask the compiler what closes a goal.** `stitchwort goal --at FILE:LINE`
   shows the goal at any point, `stitchwort search --at FILE:LINE` tries
   lemmas and the standard closers on the `?` there, each checked by the
   kernel. Take its first answer when it has one.
4. **Pick the tactic by the goal:**

| The goal | Use |
|---|---|
| both sides compute to the same value | `byComputing` |
| finitely many cases, each closed by computing or a hypothesis | `cases` |
| linear arithmetic on `Nat` or `Int` from the facts in scope | `arithmetic`, or `arithmetic [lemma]` |
| an equation of polynomials | `algebra` |
| a closed decidable proposition | `byDecision` |
| replace a side of an equation inside the goal | `rewrite lemma` (several: `rewrite a, b then t`) |
| a chain of `=`, `<=`, `<` steps | `calc` |
| induction | recursion in the theorem itself (a call on a smaller argument) |
| a fact that std already has | `stitchwort search`, then apply it |

- **Induction is recursion.** A theorem that calls itself on a structurally
  smaller argument is an induction; the call is the induction hypothesis.
  `match xs with | [] => … | [x, ..rest] => … (theorem rest)`.
- **`byComputing` is only for what computes.** `+` recurses on its first
  argument, so `1 + c` computes to `Succ c` and `c + 1` doesn't. A goal stuck
  on a variable needs a `match`, `cases`, or a lemma.
- **When to split cases.** When the goal is stuck on a variable of a type
  with several constructors (`b: Bool`, `xs: List a`), `match b with` or
  `cases` splits it. `cases then t` tries `t` in every case first. Split on
  what the goal is stuck on, not on every variable.
- **One fact per lemma.** A small lemma instantiated at the end checks where
  the same fact about the whole large function is slow. State helper lemmas
  with `?` and prove them one by one.
- **Close a conjunction with `Both p q`**, take it apart with `h.left` and
  `h.right`; prove `∃` with `Witness x proof`; flip an equation `h` with
  `h.flipped`. `≠` is a proposition, which `byComputing` can't prove; to test
  an inequality by computing, write `(a == b) = False`.
- **A failing proof is usually one of:** a statement that is false (search
  for a counterexample); a goal that needs a `match` first; a missing
  `import Std (…)` for the lemma; a type the checker couldn't infer
  (`E-CANNOT-INFER`: annotate the lambda's parameter, `(p: Person) =>
  p.name`; `E-UNSOLVED`: give the implicit, `f [x := …]`).

```sw
import Std (Nat)

def double (n: Nat): Nat := n + n

theorem double_add (a: Nat) (b: Nat): double (a + b) = double a + double b :=
  arithmetic

theorem double_zero: double 0 = 0 := byComputing

theorem add_zero_left (n: Nat): 0 + n = n := byComputing

theorem swapped (a: Nat) (b: Nat) (c: Nat): a + b + c = c + b + a :=
  calc a + b + c
    _ = c + (a + b) := arithmetic
    _ = c + b + a := arithmetic
```

## 4. The tools

All of these run from the project's folder (or take `--project DIR`), and
most take `--json`. Exit status 0 means success; each command's `--help`
lists the rest. A run with `--json` prints exactly one JSON object on
standard output, however it ends; its `ok` is true only when the status is 0
(`--json` after a bare `--`, a `run` program's own arguments, doesn't count),
and a run that fails before it has a result (an unknown
name, a project that doesn't load, a refused argument) prints
`{"ok": false, "error": {"code": …, "message": …}}`, the reason also on
standard error. Every `--json` error has that one shape: `code` is the
diagnostic's code where there is one, `E-REFUSED` for a refused request (a
missing path, a rename that is not safe) and `E-CLI` for a failure of the
command line itself (a refused argument, an unknown name). `stitchwort check` prints diagnostics with their codes.

- **`stitchwort check [NAMESPACE… | FILE…]`** type-checks and proves. With no
  target, the whole project. Results are cached, so a second run is quick.
  `check --strict` makes an open `?` an error; `check --only THEOREM` checks
  one theorem and what it needs. Example: `stitchwort check Shop.Cart`.
- **`stitchwort check --fix`** applies the fixes the checker is certain of
  (the `import` for an unknown name, the missing arms of a `match`, with `?`
  as their bodies), checks again and says what it changed. `--dry-run` prints the diff and writes nothing. Run it before
  fixing by hand: `stitchwort check --fix Shop.Cart`.
- **`stitchwort lint [NAMESPACE…]`** lists style suggestions with fixes;
  **`stitchwort lint --fix`** applies those that keep the meaning
  (same term, same statement, or convertible). Example: `stitchwort lint
  --fix Shop.Cart`.
- **`stitchwort explain CODE`** says what a diagnostic code means, with an
  example that gives it and the fixed one. `stitchwort explain --list` lists
  every code. Example: `stitchwort explain E-TYPE-MISMATCH`.
- **`stitchwort goal --at FILE:LINE[:COL]`** prints the goal and the names in
  scope at a point of a proof, without a `?` there; on a step (a `rewrite`
  rule, a `calc` line, a `match` arm) it shows the goal before and after.
  Example: `stitchwort goal --at src/Shop/Proofs.sw:42`.
- **`stitchwort search 'PATTERN'`** finds theorems, functions and
  constructors by the shape of their type, in std and the project; `_` is
  any term and `?x` a named hole. Example: `stitchwort search 'List.length
  ((_: List _) ++ _) = _'`. `--rewrite` matches either side of an equation
  (lemmas to rewrite with); `--in Std.List` narrows to a namespace.
- **`stitchwort search --at FILE:LINE[:COL]`** tries what closes the `?`
  there: lemmas applied to the goal, rewrites, and the simple closers, each
  kernel-checked. Example: `stitchwort search --at src/Shop/Proofs.sw:42`.
- **`stitchwort audit [NAMESPACE… | THEOREM]`** is the finish line for a
  proof: it fails on an open `?`, an axiom, or a failed counterexample
  search, and warns on theorems that look vacuous. Read every `✗` and `!`.
  For a vacuity warning, add a closed example theorem that applies it to
  arguments for every hypothesis (`theorem fooExample: … := foo 3
  byComputing`). Example: `stitchwort audit Shop.Cart`. For a namespace with
  a `main` it also lists what the program can do outside itself and which
  code runs as the runtime's own; `stitchwort audit Shop.Desk.main --trust`
  explains each.
- **`stitchwort audit --coverage [NAMESPACE…]`** lists each written
  definition as `proved` (a theorem's statement mentions it), `tested` (only
  a test does) or `untouched`, so you can see what has no statement yet.
  Example: `stitchwort audit --coverage Shop`.
- **`stitchwort doc NAME`** prints a declaration's full doc, its examples and
  the theorems about it: use it before writing a call to something you
  haven't used. `stitchwort doc Std.List.filterMap`, `stitchwort doc List`.
  Write `--|` docs on your own declarations; they show here and in `search`.
- **`stitchwort rename TARGET NEW`** renames a definition, type, constructor,
  field, local or namespace everywhere (moving the files of a namespace),
  checks that nothing's meaning changed, and writes only if it did not.
  Example: `stitchwort rename Shop.Cart.total subtotal`; `--dry-run` lists the
  edits first.
- **`stitchwort trial-edits EDITS.json`** applies a list of edits to a copy,
  reports the new diagnostics and the declarations whose meaning changed,
  and writes nothing unless `--apply`. It takes the output of `rename
  --dry-run --json`, or edits `{file, line, column, endLine, endColumn,
  newText}`. Use it to try a refactor across a project before committing to
  it: `stitchwort trial-edits edits.json`.
- **`stitchwort test [NAMESPACE…]`** runs `test` declarations (cached;
  `--no-cache` runs them again). **`stitchwort run FILE-OR-FUNCTION`** runs a program.
  **`stitchwort fmt FILE…`** formats source in the house style; run it
  before you finish.
- **`stitchwort agent-guide`** prints this guide. **`stitchwort version`**
  names the installed version.

## 5. Habits that work

- Start every proof from the goal the compiler prints, not from the
  statement you remember. Use `goal --at` inside a long proof to see where
  you are.
- Search before proving: `stitchwort search` a statement's shape, or a
  function's type, in std, before writing a lemma that may exist.
- Break the program once and check the proofs fail (change a `<=` to `<`).
  A proof that still checks proves nothing about the code you meant. Put the
  program back afterwards.
- In application code, give the problem's nouns small types (records by
  default, `Pass` and not a bare `List Bool`), with their operations as
  methods (`pass.seatId`). Name the arguments at a call that passes several
  numbers or booleans: `Parse.repeat (atLeast := 1) (atMost := 3) p`.
- Comments say what the code can't: why, invariants, units. Don't narrate
  the next line. A theorem whose proof runs past about 15 lines ends its doc
  with the proof idea in a sentence or two.
- If a statement is false without a narrowing or a new condition, stop and
  report it with the counterexample. Don't edit the statement quietly.
