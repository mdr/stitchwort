-- match-refinement.md R2: below `let p := e else x`, and in an arm of an
-- unnamed `match e with`, `arithmetic`, `byComputing` and a record literal
-- that leaves out a proof field have the equation `e = p`, as `[auto]`
-- arguments do (match-auto-hidden-equation.sw), though `e` is in neither
-- the goal nor a hypothesis at the `match`: when they fail without it, the
-- arms are checked again with it.
import Std (byComputing, Fail, List, Option)

type Headed = { items: List Nat, first: Nat, isHead: items.head = Some first }

def needsLength (xs: List Nat) (nonEmpty: 1 ≤ xs.length): Nat := xs.length

-- `arithmetic`, from `xs.length = Succ n`.
def viaArithmetic (xs: List Nat): {Fail} Nat :=
  let Succ _ := xs.length else Fail.fail "empty"
  needsLength xs arithmetic

-- The same in an arm.
def viaArithmeticMatch (xs: List Nat): Nat := match xs.length with
  | 0 => 0
  | Succ _ => needsLength xs arithmetic

-- `byComputing` proves `xs.head = Some first` along the equation.
def viaComputing (xs: List Nat): {Fail} Headed :=
  let Some first := xs.head else Fail.fail "empty"
  { items = xs, first = first, isHead = byComputing }

-- A record literal leaving out the proof field finds the equation.
def viaRecord (xs: List Nat): {Fail} Headed :=
  let Some first := xs.head else Fail.fail "empty"
  { items = xs, first }

-- Named, `byComputing` has the equation too.
def viaComputingNamed (xs: List Nat): {Fail} Headed := match h: xs.head with
  | Some first => { items = xs, first = first, isHead = byComputing }
  | _ => Fail.fail "empty"

-- A chain of `let … else` lines whose last line wants every equation: each
-- line is checked again with its equation once in each context, not three
-- times per combination of lines.
def needsFour (ws xs ys zs: List Nat) (h: 4 ≤ ws.length + xs.length + ys.length + zs.length): Nat := 4

def fourLengths (ws xs ys zs: List Nat): {Fail} Nat :=
  let Succ _ := ws.length else Fail.fail "w"
  let Succ _ := xs.length else Fail.fail "x"
  let Succ _ := ys.length else Fail.fail "y"
  let Succ _ := zs.length else Fail.fail "z"
  needsFour ws xs ys zs arithmetic

-- Nested, the inner arm wanting both equations: the inner `match`'s retry
-- fails while the outer one's equation is missing, and is tried again once
-- the outer `match` has it.
theorem zeroSum ∀ (a b: Nat) (h: a + b = 0): a = 0 := arithmetic

theorem needBoth ∀ (f g: Nat → Nat) (n: Nat): f n + g n ≤ f n + g n := match f n with
  | 0 =>
    match g n with
      | 0 =>
        (match zeroSum (f n) (g n) arithmetic with
          | _ => arithmetic)
      | _ => arithmetic
  | _ => arithmetic

def zeroSumOf (a b: Nat) (h: a + b = 0): Nat := 0

def needBothProgram (f g: Nat → Nat) (n: Nat): Nat := match f n with
  | 0 =>
    match g n with
      | 0 => zeroSumOf (f n) (g n) arithmetic
      | _ => 1
  | _ => 2
