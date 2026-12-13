--| Binary search over the numbers from `low` up to `high`, for the first at
--| which a test fails, as Rust's `slice::partition_point`. Without knowing
--| anything about the test, the answer is one at which it fails right after
--| one at which it holds ([`Nat.partitionPointBounds`]); when the test holds up
--| to some point and fails after it, the answer is that point
--| ([`Nat.partitionPointSpec`]).

--| The first number from `low` up to, not including, `high` at which `p`
--| fails, if `p` holds before it and fails after; `high` if `p` holds
--| throughout. Each step halves the range, so `p` is tried about log2
--| (high - low) times.
@[tailrec]
def Nat.partitionPoint (low high: Nat) (p: Nat → Bool): Nat
    decreasing high - low
:=
  if apart: low < high then
    let middle := (low + high) / 2
    if p middle then Nat.partitionPoint (middle + 1) high p else Nat.partitionPoint low middle p
  else low

test "the first number at which the test fails" := Nat.partitionPoint 0 10 (n => n < 7) == 7
test "high when the test never fails" := Nat.partitionPoint 3 10 (n => True) == 10
test "low when the test fails at once" := Nat.partitionPoint 3 10 (n => False) == 3
test "low for an empty range" := Nat.partitionPoint 5 5 (n => n < 7) == 5

--| One step of the search: a halving while the range is not empty.
theorem Nat.partitionPointSplit ∀ (low high: Nat) (p: Nat → Bool)
    (apart: low < high):
    Nat.partitionPoint low high p
      = (if p ((low + high) / 2) then Nat.partitionPoint ((low + high) / 2 + 1) high p
         else Nat.partitionPoint low ((low + high) / 2) p) :=
  rewrite Nat.partitionPoint.unfold low high p then
    Decidable.elimEq _ _ _ _ (isApart => byComputing) (notApart => (notApart apart).impossible)

--| The search ends at `low` once the range is empty.
theorem Nat.partitionPointDone ∀ (low high: Nat) (p: Nat → Bool)
    (close: high ≤ low):
    Nat.partitionPoint low high p = low :=
  rewrite Nat.partitionPoint.unfold low high p then
    Decidable.elimEq _ _ _ _ (isApart => cases) (notApart => byComputing)

--| What the search's answer is, for any test: from `low` to `high`; `p` holds just before it, unless it is `low`;
--| and `p` fails at it, unless it is `high`.
--| * `atLeastLow`: the answer is at least `low`.
--| * `atMostHigh`: the answer is at most `high`.
--| * `holdsBefore`: the answer is `low`, or `p` holds at the number before it.
--| * `failsAt`: the answer is `high`, or `p` fails at it.
type Nat.PartitionPointBounds (low high: Nat) (p: Nat → Bool): Prop = {
  atLeastLow: low ≤ Nat.partitionPoint low high p,
  atMostHigh: Nat.partitionPoint low high p ≤ high,
  holdsBefore: (Nat.partitionPoint low high p = low) ∨ (p (Nat.partitionPoint low high p - 1) = True),
  failsAt: (Nat.partitionPoint low high p = high) ∨ (p (Nat.partitionPoint low high p) = False)
}

--| The search's answer is within the range, `p` holds just before it and fails at it, except at the ends
--| (`Nat.PartitionPointBounds`).
theorem Nat.partitionPointBounds ∀ (low high: Nat) (p: Nat → Bool)
    (ordered: low ≤ high):
    Nat.PartitionPointBounds low high p
    decreasing high - low
:=
  match apart: Nat.leq (Succ low) high with
    | True =>
      let middle := (low + high) / 2
      match held: p middle with
        | True =>
          let { atLeastLow, atMostHigh, holdsBefore, failsAt } :=
            Nat.partitionPointBounds (middle + 1) high p (arithmetic)
          let found := Nat.partitionPoint (middle + 1) high p
          let same: Nat.partitionPoint low high p = found := rewrite Nat.partitionPointSplit low high p apart.read, held
          {
            atLeastLow = rewrite same then arithmetic,
            atMostHigh = rewrite same then atMostHigh,
            holdsBefore = rewrite same then
              match holdsBefore with
                | Inr holds => Inr holds
                | Inl first =>
                  let previous: found - 1 = middle := arithmetic
                  Inr (rewrite previous then held),
            failsAt = rewrite same then failsAt
          }
        | False =>
          let { atLeastLow, atMostHigh, holdsBefore, failsAt } := Nat.partitionPointBounds low middle p (arithmetic)
          let found := Nat.partitionPoint low middle p
          let same: Nat.partitionPoint low high p = found := rewrite Nat.partitionPointSplit low high p apart.read, held
          {
            atLeastLow = rewrite same then atLeastLow,
            atMostHigh = rewrite same then arithmetic,
            holdsBefore = rewrite same then holdsBefore,
            failsAt = rewrite same then
              match failsAt with
                | Inr fails => Inr fails
                | Inl last => Inr (rewrite last then held)
          }
    | False =>
      let done := Nat.partitionPointDone low high p apart.read
      {
        atLeastLow = rewrite done then Nat.leRefl low,
        atMostHigh = rewrite done then ordered,
        holdsBefore = rewrite done then Inl byComputing,
        failsAt = rewrite done then Inl (arithmetic)
      }

--| When `p` holds up to some point and fails after it, the answer is that
--| point. That is, `p` holds at every number from `low` before it, and fails
--| at every number from it up to `high`.
theorem Nat.partitionPointSpec ∀ (low high: Nat) (p: Nat → Bool)
    (ordered: low ≤ high)
    (monotone: ∀ (smaller larger: Nat) => smaller ≤ larger → p larger = True → p smaller = True):
    (∀ (n: Nat) => low ≤ n → n < Nat.partitionPoint low high p → p n = True)
      ∧ (∀ (n: Nat) => Nat.partitionPoint low high p ≤ n → n < high → p n = False) :=
  let { atLeastLow = above, atMostHigh = below, holdsBefore = before, failsAt = after } :=
    Nat.partitionPointBounds low high p ordered
  let found := Nat.partitionPoint low high p
  Both
    (n atLeast under =>
      match before with
        | Inl first => Void.impossible (arithmetic)
        | Inr holds => monotone n (found - 1) (arithmetic) holds)
    (n atLeast under =>
      match after with
        | Inl last => Void.impossible (arithmetic)
        | Inr fails =>
          match held: p n with
            | False => byComputing
            | True => Void.impossible (Bool.falseNotTrue (Eq.trans fails.flipped (monotone found n atLeast held))))
