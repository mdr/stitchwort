--| Slice 3's formatter on small cases: blocks, `let`, `if` and `match`.
--| The harness (`dev/fmt-twin s3`) compares every declaration within slices
--| 1 to 3 with the Rust formatter's; these pin the rules' main shapes, each
--| expected text being `stitchwort fmt`'s.

namespace Fmt.Tests
import Fmt (..)

test "a block keeps its lines, its blank lines and comments, and a `let` its type" :=
  formats "def a: Nat :=\n  let x := 1\n  let y:Nat := x+2\n\n\n  -- comment\n  f x y\n"
      "def a: Nat :=\n  let x := 1\n  let y: Nat := x + 2\n\n  -- comment\n  f x y\n"

test "an `if` is one line if it fits, else a clause a line; an `else if` chain never one line" :=
  formats
      "def b: Nat := if c then d else e\ndef c: Nat := if someLongConditionName aaaaaaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbbbbbbbb then someValueHereThatIsLong cccccccccc else dddddddddddddddddddddd eeeeeeeeeee\ndef d: Nat := if a then b else if c then d else e\n"
      "def b: Nat := if c then d else e\ndef c: Nat :=\n  if someLongConditionName aaaaaaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbbbbbbbb then someValueHereThatIsLong cccccccccc\n  else dddddddddddddddddddddd eeeeeeeeeee\ndef d: Nat :=\n  if a then b\n  else if c then d\n  else e\n"

test "a `match` hugs the `:=` line, one arm sharing its line, a nested `match` below its arm" :=
  formats
      "def e: Nat := match x with | Zero => 1\ndef h: Nat := match a, b with\n  | Cons x _, n if n > 0 => match y with\n    | z => z\n  | _, _ => 0\n"
      "def e: Nat := match x with | Zero => 1\ndef h: Nat := match a, b with\n  | Cons x _, n if n > 0 =>\n    match y with\n      | z => z\n  | _, _ => 0\n"

test "an expression `let` lines up after its `;`, a lambda before the `;` keeps its body" :=
  formats "def e: Nat := (let x := 1; -- semi\n  x + 1)\ndef f: Nat := (let g := y => y; g 1)\n"
      "def e: Nat :=\n  (let x := 1; -- semi\n   x + 1)\ndef f: Nat := (let g := y => y; g 1)\n"

test "a block in brackets opens below them, and a block branch below its keyword" :=
  formats "def i: Nat := f (\n  let x := 1\n  x)\ndef j: Nat :=\n  if a then\n    let x := 1\n    x\n  else\n    2\n"
      "def i: Nat := f (\n  let x := 1\n  x)\ndef j: Nat :=\n  if a then\n    let x := 1\n    x\n  else 2\n"

test "a comment after the last parameter puts a `match` body below the header" :=
  formats "def a (x: Nat) -- about x\n    : Nat := match x with\n  | Zero => 1 -- one\n  -- the rest\n  | Succ n => n\n"
      "def a (x: Nat) -- about x\n    : Nat :=\n  match x with\n    | Zero => 1 -- one\n    -- the rest\n    | Succ n => n\n"

test "a later block line starting with `-` is outside the slice" :=
  refuses "def i (x y: Int): Int :=\n  let z := x + y\n  - z\n"

test "an own-line comment between an expression `let`'s `:=` and its value keeps the value at the block's column and the body after the `;`" :=
  formats "def bracketed: Nat :=\n  (let x :=\n  -- c\n  1; x)\n\ndef plain: Nat :=\n  let x :=\n  -- c\n  1; x\n"
      "def bracketed: Nat :=\n  (let x :=\n  -- c\n  1; x)\n\ndef plain: Nat :=\n  let x :=\n  -- c\n  1; x\n"

test "a comment that makes the end of a `let`'s value a block puts the `;` on a line of its own, as the Rust formatter does (SW-8960, SW-8971)" :=
  formats
      "def a (n: Nat): Nat :=\n  let y := match a with | None => -- c\n          1\n    ; y + 1\n\ndef b (n: Nat): Nat := g (let y := x => -- c\n          1\n     ; y + 1)\n\ndef c (n: Nat): Nat := g (let y := if c then 1 else -- c\n          2\n     ; y + 1)\n\ndef d (n: Nat): Nat :=\n  let y :=\n        -- c\n        match a with\n          | None =>\n            let v := 1\n            v\n    ; y + 1\n"
      "def a (n: Nat): Nat :=\n  let y :=\n      match a with\n        | None => -- c\n          1\n    ;\n  y + 1\n\ndef b (n: Nat): Nat :=\n  g\n    (let y :=\n         x => -- c\n           1\n       ;\n     y + 1)\n\ndef c (n: Nat): Nat :=\n  g\n    (let y :=\n         if c then 1 else -- c\n           2\n       ;\n     y + 1)\n\ndef d (n: Nat): Nat :=\n  let y :=\n      -- c\n      match a with\n        | None =>\n          let v := 1\n          v\n    ;\n  y + 1\n"

test "in a header, a commented value stays on the `:=` line, and one that holds a `let` does anywhere (SW-8971)" :=
  formats
      "theorem a ∀ (n: Nat): (let y := x => f a -- c\n      (x => x); y = 1) := h\n\ndef b (n: Nat): Nat :=\n  let y := x => f a -- c\n      (let z := 1; z); y\n"
      "theorem a ∀ (n: Nat):\n    (let y := x => f a -- c\n      (x => x); y = 1) :=\n  h\n\ndef b (n: Nat): Nat := let y := x => f a -- c\n  (let z := 1; z); y\n"

test "a call hugs no lambda with a comment before its `=>` (SW-8971)" :=
  formats "def a: Nat := f a (x\n    -- c\n    => x)\n" "def a: Nat :=\n  f a\n    (x\n      -- c\n      =>\n      x)\n"

test "a comment after a theorem's name comes after the `∀` put there (SW-8971)" :=
  formats "theorem a -- c\n    (n: Nat): P := h\n" "theorem a ∀ -- c\n    (n: Nat):\n    P :=\n  h\n"

test "an `if` in a block keeps its `else` at or right of the line it starts on (SW-8971)" :=
  formats "def f: Nat :=\n  let -- c\n    y := if a then 1 else if b then 2 else 3;\n  y + 1\n"
      "def f: Nat :=\n  let -- c\n    y := if a then 1\n    else if b then 2\n    else 3;\n  y + 1\n"

test "a `match` with one arm keeps its line in a line of an arm's block, but not in the last or as the arm's body (SW-9067)" :=
  let written :=
    "def f (o: Option Nat): Nat := match o with\n  | Some x =>\n    let w := match y with | Err e => e\n    match z with | Err e => e\n    match w with\n      | Err e => e\n  | None =>\n    match y with\n      | Err e => e\n"
  let two :=
    "def f (o: Option Nat): Nat := match o with\n  | Some x =>\n    let w := match y with\n      | Ok v => v\n      | Err e => e\n    w\n  | None => 0\n"
  formats written written && formats two two

test "a `match` with one arm keeps its line in round brackets inside an arm, where no arm can come next (SW-9088)" :=
  let written :=
    "def f (o: Option Nat): Nat := match o with\n  | Some x => g (match x with | Err e => e) (y => match y with | Err e => e)\n  | None => (match o with | Err e => e) + 1\n"
  let block :=
    "def f (o: Option Nat): Nat := match o with\n  | Some x => g x (y =>\n    let z := y\n    match z with | Err e => e)\n  | None => 0\n"
  let nested :=
    "def f (o: Option Nat): Nat := match o with\n  | Some x =>\n    g\n      (match x with\n        | Err e =>\n          match e with\n            | Err d => d)\n  | None => 0\n"
  formats written written && formats block block && formats nested nested

test "a `match` with one arm keeps its line in a list's or tuple's brackets inside an arm (SW-9103)" :=
  let written :=
    "def f (o: Option Nat): Nat := match o with\n  | Some x => g [match x with | Err e => e, 2] (match x with | Err e => e, 1)\n  | None => g x [match x with | Err e => e]\n"
  let nested :=
    "def f (o: Option Nat): Nat := match o with\n  | Some x => (\n    match x with\n      | Err e =>\n        match e with\n          | Err d => d,\n    1\n  )\n  | None => 0\n"
  formats written written && formats nested nested

test "the arms of a `match` in brackets that heads a call are at 2 from its line, the arguments after it at 4 (SW-9063)" :=
  let one := "def f: Nat :=\n  (match n with\n    | 0 => a\n    | _ => b) x\n"
  let filled := "def f: Nat :=\n  (match n with\n    | 0 => a\n    | _ => b) x y\n    (g x)\n"
  let below := "def f: Nat :=\n  (match n with\n    | 0 => a\n    | _ => b)\n    (g x)\n"
  let argument := "def f: Nat :=\n  g x\n    (match n with\n      | 0 => a\n      | _ => b)\n"
  formats one one
    && formats filled filled
    && formats below below
    && formats argument argument
    && formats
        "def f: Nat :=\n  (match n with\n    | 0 => a\n    | _ => b) aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb x (g x)\n"
        "def f: Nat :=\n  (match n with\n    | 0 => a\n    | _ => b) aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\n      bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb x\n      (g x)\n"

test "the body of a lambda in brackets that heads a call is at 2 from its line, the arguments after it at 4 (SW-9089)" :=
  let one := "def f: Nat :=\n  (n =>\n    let x := 1\n    x + n) y\n"
  let filled := "def f: Nat :=\n  (n =>\n    let x := 1\n    x + n) y z\n    (g x)\n"
  let argument := "def f: Nat :=\n  g x\n    (n =>\n      let x := 1\n      x + n)\n    y\n"
  let short := "def f: Nat := (n => n + 1) y\n"
  formats one one && formats filled filled && formats argument argument && formats short short

test "the lines of a block in brackets that heads a call, or of double brackets, are at 2 from its line (SW-9103)" :=
  let block := "def f: Nat :=\n  (\n    let x := 1\n    x) y\n"
  let filled := "def f: Nat :=\n  (\n    let x := 1\n    x) y z\n    (g x)\n"
  let lambda := "def f: Nat :=\n  ((n =>\n    let x := 1\n    x + n)) y\n"
  let arms := "def f: Nat :=\n  ((match n with\n    | 0 => a\n    | _ => b)) y\n"
  let twice := "def f: Nat :=\n  ((\n    let x := 1\n    x)) y\n"
  let argument := "def f: Nat :=\n  g x\n    (\n      let x := 1\n      x)\n    y\n"
  formats block block
    && formats filled filled
    && formats lambda lambda
    && formats arms arms
    && formats twice twice
    && formats argument argument

test "a comment before the comma doesn't displace the next matched expression (SW-8971)" :=
  formats
      "def f: Nat :=\n  (match longNamelongNamelongNamelongName a, -- c\n    longNamelongNamelongNamelongName b with\n    | Some n, _ => n\n    | None, _ => 2)\n"
      "def f: Nat :=\n  (match longNamelongNamelongNamelongName a, -- c\n      longNamelongNamelongNamelongName b with\n    | Some n, _ => n\n    | None, _ => 2)\n"
