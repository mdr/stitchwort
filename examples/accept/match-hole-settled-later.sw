-- expect-warning: W-MATCH-NOT-FOUND
-- A `_` in what a named `match` is on, settled only after the `match` was
-- read: by a comparison of ability rows that had to wait, or by a `rewrite`
-- that proves the `_`s of its rule itself. Nothing may take it for something
-- else before, or refuse it: its programs come from a review of a change that
-- did (docs/reviews/SW-8364-hole.md).
import Std.Effect (Effects)
import Std (Nat, Bool, List)

def Fam (n: Nat): Type := match n with
  | 0 => Nat
  | Succ _ => Bool

type RowIs (e: Effects) = | MkRow (n: Nat)

def IsRow [e: Effects] (f: Nat → {e} Nat): Type := RowIs e

def plain (i: Nat): Nat := i

def run [e: Effects] (n: Nat) (g: () → {e} Fam n) (r: RowIs e) (k: Nat): Bool := n == k

-- `v`'s type says the `_` is `n`, once `pure` has said that `run` performs nothing.
theorem rowWaits ∀ (n k: Nat) (v: Fam n) (pure: IsRow plain): (n == k) = True ∨ (n == k) = False :=
  match h: run _ (() => v) pure k with
    | True => Inl h
    | False => Inr h

def Tagged (tag n: Nat): Type := match n with
  | 0 => Nat
  | Succ _ => Bool

def runTagged [e: Effects] (tag n: Nat) (g: () → {e} Tagged tag n) (r: RowIs e) (k: Nat): Bool := tag == k

-- `v`'s type says the `_` is `s`; the goal has the call at `t`.
theorem goalHasAnother ∀ (s t n k: Nat)
    (v: Tagged s n) (pure: IsRow plain):
    (s == k) = True ∨ (s == k) = False ∨ runTagged t n (() => v) pure k = True :=
  match h: runTagged _ n (() => v) pure k with
    | True => Inl h
    | False => Inr (Inl h)

def runs [e: Effects] (n: Nat) (g: Nat → {e} Fam n) (h: Nat → {e} Nat) (k: Nat): {e} Bool := n == k

-- Its term is in the hash snapshot: it could change with the verdict the same.
theorem sameTerm ∀ (n k: Nat) (v: Nat → Fam n): (n == k) = True ∨ (n == k) = False := match h: runs _ v (i => i) k with
  | True => Inl h
  | False => Inr h

def at (xs: List Nat) (i: Nat) (ok: i < xs.length): Bool := i == 0

theorem premiseOfARule ∀ (xs: List Nat) (i a b: Nat) (ok: i < xs.length) (same: a = b): a + 0 = b + 0 :=
  rewrite (match h: at xs i _ with
        | True => same
        | False => same: a = b) then
    byComputing

theorem lemmaInARule ∀ (xs: List Nat) (i a b: Nat)
    (ok: i < xs.length)
    (lemma: ∀ (t: Bool) => at xs i ok = t → a = b):
    a + 0 = b + 0 :=
  rewrite ((match h: at xs i _ with
        | True => lemma True h
        | False => lemma False h): a = b) then
    byComputing

-- The proof beside it says the number too.
theorem numberByTheProof ∀ (xs: List Nat) (i a b: Nat) (ok: i < xs.length) (same: a = b): a + 0 = b + 0 :=
  rewrite ((match h: at xs _ _ with
        | True => same
        | False => same): a = b) then
    byComputing
