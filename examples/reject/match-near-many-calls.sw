-- expect-error: E-REFL
-- A goal that hides more calls than the search for one like the `match`'s opens: `STITCHWORT_TRACE_NEAR` says that it stopped (SW-8420).
import Std (Nat, byComputing)

def look (n other: Nat): Nat := match n with
  | 0 => other
  | Succ k => k

def four (n: Nat): Nat := look (n * 2) 0 + look (n * 3) 0 + look (n * 4) 0 + look (n * 5) 0

def sixteen (n: Nat): Nat := four (n * 2) + four (n * 3) + four (n * 4) + four (n * 5)

def many (n: Nat): Nat := sixteen (n * 2) + sixteen (n * 3) + sixteen (n * 4) + sixteen (n * 5)

theorem manyIsSeven ∀ (n: Nat): many n + many (n * 7) + many (n * 9) + many (n * 11) = 7 :=
  match look (n * 2) (n * 9) with
    | 0 => byComputing
    | _ => byComputing
