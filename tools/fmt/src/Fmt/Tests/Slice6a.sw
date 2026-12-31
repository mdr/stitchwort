--| Slice 6a's formatter on small cases: `rewrite` with its rules, `<-`,
--| `at`, `then` chains and `repeatedly`, `cases` with names and `then`,
--| facts, `calc` and `↔`. The harness (`dev/fmt-twin s6a`) compares every
--| declaration within the slices with the Rust formatter's; these pin the
--| main shapes, each expected text being `stitchwort fmt`'s.

namespace Fmt.Tests
import Fmt (..)
import Fmt.Later (formatWithin)

test "rewrite on one line: `<-`, `at`, `then` chains, `repeatedly` and facts" :=
  formats
      "theorem a: P := rewrite <- h, g x at k then rfl\ntheorem b: P := rewrite h, g\ntheorem c: P := rewrite a then rewrite b then arithmetic [h, g]\ntheorem d: P := rewrite repeatedly [a, <- b] at h then algebra\n"
      "theorem a: P := rewrite <- h, g x at k then rfl\ntheorem b: P := rewrite h, g\ntheorem c: P := rewrite a then rewrite b then arithmetic [h, g]\ntheorem d: P := rewrite repeatedly [a, <- b] at h then algebra\n"

test "a long `rewrite` puts its body below at 2, and its rules one a line at 4 when they don't fit" :=
  formats
      "theorem f: P := rewrite aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb, cccccccccccccccccccccccccccccccccc then rfl\ntheorem h: P := rewrite aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb then ccccccccccccccccccccccccccccccc dddddddd\ntheorem l: P := rewrite a then\n  let x := 1\n  x\n"
      "theorem f: P :=\n  rewrite aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,\n      bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb,\n      cccccccccccccccccccccccccccccccccc then\n    rfl\ntheorem h: P :=\n  rewrite aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb then\n    ccccccccccccccccccccccccccccccc dddddddd\ntheorem l: P :=\n  rewrite a then\n    let x := 1\n    x\n"

test "comments in a `rewrite` keep it broken" :=
  formats
      "theorem a: P := rewrite h, -- why\n  g then rfl\ntheorem b: P := rewrite h then -- next\n  rfl\ntheorem d: P :=\n  -- above\n  rewrite h,\n    -- before g\n    g then rfl\n"
      "theorem a: P :=\n  rewrite h, -- why\n      g then\n    rfl\ntheorem b: P :=\n  rewrite h then -- next\n    rfl\ntheorem d: P :=\n  -- above\n  rewrite h,\n      -- before g\n      g then\n    rfl\n"

test "`calc` steps one a line at 2, a blank line kept, and in an arm below the `=>`" :=
  formats
      "theorem a: x = z := calc x\n  _ = y := h1\n  _ = z := rewrite h2 then rfl\ntheorem b: x <= z := calc f x y\n\n    -- step\n    _ < z := aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\ntheorem c: P := match x with\n  | A => calc a\n    _ = b := h\n  | B => cases then rfl\n"
      "theorem a: x = z := calc x\n  _ = y := h1\n  _ = z := rewrite h2 then rfl\ntheorem b: x <= z := calc f x y\n\n  -- step\n  _ < z :=\n    aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\ntheorem c: P := match x with\n  | A =>\n    calc a\n      _ = b := h\n  | B => cases then rfl\n"

test "a `calc` after a comment ending the header puts `:=` at 2 and its steps at 4, as the golden `calc-after-result-comment` has it" :=
  formats
      "theorem a (x: Nat): x = x -- note\n:= calc x\n    _ = x\ntheorem b (x: Nat): x = x -- note\n:=\n  calc x\n    _ = x\n"
      "theorem a ∀ (x: Nat): x = x -- note\n  := calc x\n    _ = x\ntheorem b ∀ (x: Nat): x = x -- note\n  := calc x\n    _ = x\n"

test "a `calc` joins the `:=` line only with its whole first expression on it, as the golden `calc-first-term-too-long` has it (SW-6254)" :=
  formats
      "theorem inLet ∀ (a b: Nat) (h: a = b): a = b :=\n  let balanced: total a (e.minus factor other).terms = (e.minus factor other).constant := calc total a (e.minus factor other).terms\n    _ = a := Nat.addZero a\n    _ = b := h\n  balanced\n\ntheorem fits ∀ (a b: Nat) (h: a = b): a = b :=\n  let short: a + 0 = b := calc a + 0\n    _ = a := Nat.addZero a\n    _ = b := h\n  short\n\ntheorem top ∀ (a b: Nat) (h: a = b): a = b := calc total a (e.minus factor other).terms (e.minus factor other).constant (e.minus factor other).terms\n  _ = a := Nat.addZero a\n  _ = b := h\n"
      "theorem inLet ∀ (a b: Nat) (h: a = b): a = b :=\n  let balanced: total a (e.minus factor other).terms = (e.minus factor other).constant :=\n    calc total a (e.minus factor other).terms\n      _ = a := Nat.addZero a\n      _ = b := h\n  balanced\n\ntheorem fits ∀ (a b: Nat) (h: a = b): a = b :=\n  let short: a + 0 = b := calc a + 0\n    _ = a := Nat.addZero a\n    _ = b := h\n  short\n\ntheorem top ∀ (a b: Nat) (h: a = b): a = b :=\n  calc total a (e.minus factor other).terms (e.minus factor other).constant (e.minus factor other).terms\n    _ = a := Nat.addZero a\n    _ = b := h\n"

test "`cases` with names to split, as the Rust formatter's golden `cases-named` has it" :=
  formats
      "theorem t ∀ (a b: Bool): (a || b) = (b || a) :=   cases   a ,b   then   byComputing\n\ntheorem u ∀ (a: Bool): (a || a) = a := cases   a\n\ntheorem v ∀ (a b: Bool): (a || b) = (b || a) :=\n  cases a,  b then\n    byComputing\n"
      "theorem t ∀ (a b: Bool): (a || b) = (b || a) := cases a, b then byComputing\n\ntheorem u ∀ (a: Bool): (a || a) = a := cases a\n\ntheorem v ∀ (a b: Bool): (a || b) = (b || a) := cases a, b then byComputing\n"

test "comments among a `cases`'s names, and a long one, print as Rust's" :=
  formats
      "theorem a: P := cases x -- c\n  , y then rfl\ntheorem b: P := cases x,\n  -- above y\n  y then rfl\ntheorem c: P := cases aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb, cccccccccccccccc then ddddddddddddddddd eeeeeeeeeeeeeeeeeeeeeeeeeeeee\n"
      "theorem a: P := cases x, -- c\n  y then rfl\ntheorem b: P :=\n  cases x,\n    -- above y\n    y then rfl\ntheorem c: P :=\n  cases aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb, cccccccccccccccc then ddddddddddddddddd\n      eeeeeeeeeeeeeeeeeeeeeeeeeeeee\n"

test "a long `↔` breaks before the operator" :=
  formats
      "theorem i (p q: Prop): p ↔ q := aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa ↔ bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\n"
      "theorem i ∀ (p q: Prop): p ↔ q :=\n  aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa ↔ bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\n"

test "a comment on `<-`, one above a `calc` step's `:=`, and a `calc` whose first expression could hug are outside the slice" :=
  refuses "theorem a: P := rewrite <- -- c\n  h then rfl\n"
    && refuses "theorem b: P := calc x\n  _ = y\n    -- c\n    := h\n"
    && refuses "theorem c: P := calc f [x]\n  _ = y := h\n"

test "a bounded `∀` or `∃` binder, plain, with the variable's type or with several names, is refused: the parser has no such parameter (SW-5398, SW-6872)" :=
  fails "def a: Prop := ∀ (x ∈ xs) => x > 0\n"
    && fails "def b: Prop := ∃ (x ∈ xs) => x > 0\n"
    && fails "def c: Prop := ∀ ((x: Int) ∈ xs) => x > 0\n"
    && fails "theorem d ∀ (xs: List Nat): ∀ (x ∈ xs) => x ∈ xs := x mem => mem\n"
    && fails "def e: Prop := ∀ (x y ∈ xs) => x ≠ y\n"
    && fails "def f: Prop := ∃ (x y z ∈ xs) => x ≠ y\n"
    && fails "def g: Prop := ∀ (x ∈ xs) (y ∈ xs) => x ≠ y\n"

test "a list of plain values with a comment inside is never filled: a trailing comment before more items breaks it, one that ends it keeps it on its line" :=
  formats "theorem a: P := rewrite [1, -- c\n  2, 3] then rfl\ntheorem b: P := rewrite [1, 2, 3, -- c\n  ] then rfl\n"
      "theorem a: P :=\n  rewrite [\n        1, -- c\n        2,\n        3\n      ] then\n    rfl\ntheorem b: P := rewrite [1, 2, 3] -- c\n  then rfl\n"

test "an expression `let`'s lambda or `if` value with a comment inside starts below `:=` and keeps its lines at that column, as the golden `let-value-internal-comment` has it (SW-5204, SW-5402)" :=
  formats
      "def a (b: Bool): Nat := (let y := if b then 1\n-- c\n else 2; y + 10)\ndef c (b: Bool): Nat := (let y := if b then 1 -- c\n else if b then 2 else 3; y + 10)\ndef d (p: Nat): Nat :=\n  (let size := x => -- c\n  p; size 1)\n"
      "def a (b: Bool): Nat :=\n  (let y :=\n  if b then 1\n  -- c\n  else 2; y + 10)\ndef c (b: Bool): Nat :=\n  (let y :=\n  if b then 1 -- c\n  else if b then 2\n  else 3; y + 10)\ndef d (p: Nat): Nat :=\n  (let size :=\n  x => -- c\n  p; size 1)\n"

test "a `calc` after an own-line comment before `:=` puts `:=` at 2 and its steps at 4, as the golden `calc-after-result-own-line-comment` has it (SW-5368, SW-5402)" :=
  formats
      "theorem a (x: Nat): x = x\n-- note\n:= calc x\n    _ = x\ntheorem b (x: Nat): x = x\n  -- one\n\n  -- two\n  := calc x\n    _ = x := rfl\n"
      "theorem a ∀ (x: Nat): x = x\n  -- note\n  := calc x\n    _ = x\ntheorem b ∀ (x: Nat): x = x\n  -- one\n\n  -- two\n  := calc x\n    _ = x := rfl\n"

test "a cost bound's `where` after a theorem's statement is outside the slices (SW-5565)" :=
  refuses "theorem a: f.time ∈ O (n) where n := xs.length := h\n"

test "a quantifier after `¬` needs no brackets, as the Rust formatter's golden `not-quantifier` has it (SW-6284)" :=
  formats
      "theorem a:   ¬∀ (n:Nat) => n = 0 := sorry\n\ntheorem b: ¬ ∃ (n: Nat)=>n+1 = 0 := sorry\n\ntheorem c: 1 = 1 ∧ ¬∀ (n: Nat) => n = 0 := sorry\n\ntheorem d: (¬∀ (n: Nat) => n = 0) ∧ 1 = 1 := sorry\n\ntheorem e: ¬¬∀ (n: Nat) => n = n := sorry\n\ntheorem f: ¬(∀ (n: Nat) => n = 0) := sorry\n"
      "theorem a: ¬∀ (n: Nat) => n = 0 := sorry\n\ntheorem b: ¬∃ (n: Nat) => n + 1 = 0 := sorry\n\ntheorem c: 1 = 1 ∧ ¬∀ (n: Nat) => n = 0 := sorry\n\ntheorem d: (¬∀ (n: Nat) => n = 0) ∧ 1 = 1 := sorry\n\ntheorem e: ¬¬∀ (n: Nat) => n = n := sorry\n\ntheorem f: ¬(∀ (n: Nat) => n = 0) := sorry\n"

test "a long `¬∀` breaks as the Rust formatter's golden `not-quantifier` has it (SW-6284)" :=
  formats
      "theorem g: ¬∀ (someVeryLongName: Nat) (anotherVeryLongName: Nat) => someVeryLongName + anotherVeryLongName = anotherVeryLongName + someVeryLongName ∧ someVeryLongName = 0 := sorry\n"
      "theorem g: ¬∀ (someVeryLongName anotherVeryLongName: Nat) => someVeryLongName + anotherVeryLongName\n      = anotherVeryLongName + someVeryLongName\n      ∧ someVeryLongName = 0 :=\n  sorry\n"

test "an `if` line, an `if` with no `else` followed by more lines of its block, is refused: no slice has it yet (D4065)" :=
  fails "def a (b: Bool): {IO} () :=\n  if b then IO.print \"x\"\n  IO.print \"y\"\n"
    && fails "def c (n: Nat): {Fail} Nat :=\n  if n == 0 then Fail.fail \"zero\"\n  n\n"

test "a `let … else`, a `let` whose pattern may not match with what happens otherwise, is refused: no slice has it yet (D4065)" :=
  fails "def a (m: Option Nat): Nat :=\n  let Some x := m else 0\n  x\n"
    && fails "def b (m: Option Nat): Nat :=\n  let Some x := m\n    else 0\n  x\n"

test "a mark that names a value, and one that takes nothing, are refused and not printed another way: no slice has attributes (SW-8648)" :=
  let plain := "def size: Nat := 1\n"
  formats plain plain
    && ["@[json.as Json.seconds]", "@[json.as   Json.seconds]", "@[json.either]", "@[json, json.either]"].all (mark =>
      refuses "${mark}\n${plain}" && fails "@[json]\ntype A = { ${mark} at: Instant }\n")

test "a `match`, a long `else` and what follows a `then` stay on their line at the end of a `let`'s value before its `;`, as the Rust formatter has them (SW-8952, SW-8958)" :=
  let name := "longName".repeat 13
  formats
      "def a (a b: Option Nat): Nat :=\n  let y: Nat := match a with | Some n => n | None => match b with | Some m => m | None => 0;\n  y + 1\n"
      "def a (a b: Option Nat): Nat :=\n  let y: Nat := match a with\n    | Some n => n\n    | None => match b with\n      | Some m => m\n      | None => 0;\n  y + 1\n"
    && formats
      "def b (n: Nat): Nat :=\n  let y := if c then 1 else ${name} n;\n  y + 1\n"
      "def b (n: Nat): Nat :=\n  let y := if c then 1\n  else ${name} n;\n  y + 1\n"
    && formats "def c (n: Nat): Nat := g (let y := rewrite h then match a with | Some n => n | None => 0; y + 1)\n"
        "def c (n: Nat): Nat :=\n  g\n    (let y := rewrite h then match a with\n       | Some n => n\n       | None => 0;\n     y + 1)\n"

test "so do an operator's last operand, a `calc` step's proof and an inner `let`'s body (SW-8958)" :=
  formats
      "def a (n: Nat): Nat :=\n  let y := 1 + match a with | Some n => n | None => match b with | Some m => m | None => 0;\n  y + 1\n"
      "def a (n: Nat): Nat :=\n  let y := 1\n    + match a with\n      | Some n => n\n      | None => match b with\n        | Some m => m\n        | None => 0;\n  y + 1\n"
    && formats
        "def b (n: Nat): Nat :=\n  let y := calc a\n    _ = b := h\n    _ = d := match a with | Some n => n | None => 0;\n  y + 1\n"
        "def b (n: Nat): Nat :=\n  let y := calc a\n    _ = b := h\n    _ = d := match a with\n      | Some n => n\n      | None => 0;\n  y + 1\n"
    && formats "def c (n: Nat): Nat :=\n  let y := let z := 1; match a with | Some n => n | None => 0;\n  y + 1\n"
        "def c (n: Nat): Nat :=\n  let y := let z := 1; match a with\n             | Some n => n\n             | None => 0;\n  y + 1\n"

test "after a `let`'s value that ends in a block, the `;` starts a line left of the block (SW-8958)" :=
  formats "def f (n: Nat): Nat :=\n  let y := match a with\n    | None =>\n      let z := 1\n      z\n   ; y + 1\n"
      "def f (n: Nat): Nat :=\n  let y := match a with\n      | None =>\n        let z := 1\n        z\n    ;\n  y + 1\n"

test "a `rewrite`, `cases`, `byWalking`, quantifier or `calc` in brackets that heads a call has its lines at 2 (SW-9112)" :=
  let rewritten := "theorem a: P :=\n  (rewrite h then\n    let x := 1\n    x) y z\n    (g x)\n"
  let split := "theorem b: P :=\n  (cases then\n    let x := 1\n    x) y\n"
  let walked := "theorem c: P :=\n  (byWalking [h] then\n    let x := 1\n    x) y\n"
  let quantified :=
    "def d: P :=\n  (∀ (aaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbbb: Nat) => someLongFunctionName aaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbbb\n      cccccccccccccccccccc) z\n"
  let existing :=
    "def e: P :=\n  ((∃ (aaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbb: Nat) => someLongFunctionName aaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbb\n      cccccccccccccccccccc)) z\n"
  let steps := "theorem f: P :=\n  (calc a\n    _ = b := h\n    _ = c := k).trans x y\n    (g x)\n"
  let argument := "theorem g: P :=\n  f x\n    (calc a\n      _ = b := h\n      _ = c := k)\n    y\n"
  let short := "theorem h: P := (rewrite h then x) y\n"
  formats rewritten rewritten
    && formats split split
    && formats walked walked
    && formats quantified quantified
    && formats existing existing
    && formats steps steps
    && formats argument argument
    && formats short short

test "an operator, call, annotation or prefix with a `match` in it that heads a call has its lines at 2 (SW-9174)" :=
  let operator := "def a: P :=\n  (b\n    + (match n with\n      | 0 => x\n      | _ => y)) z\n    (g x)\n"
  let called := "def b: P :=\n  (g\n    (match n with\n      | 0 => x\n      | _ => y)) z\n"
  let annotated := "def c: P :=\n  (match n with\n    | 0 => x\n    | _ => y: T) z w\n"
  let negated := "def d: P :=\n  (!(match n with\n    | 0 => x\n    | _ => y)).f z\n"
  let twice := "def e: P :=\n  ((g (x =>\n    let y := 1\n    y))) z\n"
  let short := "def f: P := (compose g (x => x)) z\n"
  formats operator operator
    && formats called called
    && formats annotated annotated
    && formats negated negated
    && formats twice twice
    && formats short short

test "a call with a lambda in it that heads a call stays on one line where it fits, and a body goes below for that (SW-9195)" :=
  let name := "longName".repeat 5
  let body := "someName".repeat 9
  ["(xs.foldLeft t (x => ${body}))", "(x => g ${body})", "(a + (x => ${body}))"].all (head =>
    [".get key", " y", " y z (g x)"].all (call =>
      let below := "def ${name}: P :=\n  ${head}${call}\n"
      formats below below && formats "def ${name}: P := ${head}${call}\n" below)
      && (let quantified := "def f: P :=\n  ∀ (${name}: Nat) =>\n    ${head}.get key\n"; formats quantified quantified))

test "a comment above the `[` after `repeatedly` leaves the set on one line (SW-8971)" :=
  formats "theorem a ∀ (n: Nat): P :=\n  rewrite repeatedly\n      -- c\n      [h, k] then 0\n"
      "theorem a ∀ (n: Nat): P :=\n  rewrite repeatedly\n      -- c\n      [h, k] then\n    0\n"

test "a `calc`'s steps are right of the line it starts on (SW-8971)" :=
  formats "def f: Nat :=\n  let y\n    -- c\n    := calc a\n      _ = b := h\n      _ = c;\n  y + 1\n"
      "def f: Nat :=\n  let y\n    -- c\n    := calc a\n      _ = b := h\n      _ = c;\n  y + 1\n"

test "a comment before the comma doesn't displace a row's next ability (SW-8971)" :=
  formats "def f: {A b, -- c\n  longNamelongNamelongNamelongName a b c} Nat := 1\n"
      "def f: {A b, -- c\n        longNamelongNamelongNamelongName a b c} Nat :=\n  1\n"

test "a `let` that binds with `←` is outside the slices, as a token none of them has" :=
  formatWithin "def a: Option Nat :=\n  let x ← b\n  Some x\n" == Err "outside slice 6a: `←`"
