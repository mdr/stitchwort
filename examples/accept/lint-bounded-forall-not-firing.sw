-- None of these is a binder `(x ∈ c)` writes shorter: one already written so,
-- a named premise that the rest uses, a premise that isn't directly after its
-- variable, a `c` that mentions the variable, and a theorem's header binders
-- (`(x: T) (mem: x ∈ xs)` before the colon, D3844) or a premise after the
-- header's colon.
import Std (List, Nat)

def written (xs: List Nat): Prop := ∀ (x ∈ xs) => x = x

def used (xs: List Nat): Prop := ∀ (x: Nat) (mem: x ∈ xs) => mem = mem

def separated (xs: List Nat): Prop := ∀ (x y: Nat) => x ∈ xs → y = y

def selfRange (xs: List (List Nat)): Prop := ∀ (x: List Nat) => x ∈ [x, ..xs] → x = x

theorem headerParameters ∀ (x: Nat) (xs: List Nat) (mem: x ∈ xs): x = x := byComputing

theorem headerAfterColon ∀ (xs: List Nat) (x: Nat): x ∈ xs → x = x := _ => byComputing

def existsWritten (xs: List Nat): Prop := ∃ (x ∈ xs) => x = x
