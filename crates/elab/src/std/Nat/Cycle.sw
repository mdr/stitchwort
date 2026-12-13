--| Stepping round a circle of `n` places: the lemmas behind `T.after` and
--| `T.before` of a declared enumeration.
-- A file of its own, so that programs without an enumeration don't check
-- these.

-- A step forwards by `k` from the place numbered `i` lands at `(i + k) % n`.
-- A step back by `k` is a step forwards by `n - k % n`, which is `n`, a whole
-- turn, when `k` is a multiple of `n`.

--| Going `n - k % n` places on and then `k` more is a whole number of turns:
--| the remainder is what you started with.
theorem Nat.cycleBack ∀ (a k n: Nat) (ok: n ≠ 0): (a + (n - k % n) + k) % n = a % n :=
  let r: k % n < n := Nat.modLess k n ok
  let e: k = k / n * n + k % n := Nat.divModEq k n
  calc (a + (n - k % n) + k) % n
    _ = (n + a + k / n * n) % n := Eq.cong (t => t % n) (arithmetic)
    _ = (n + a) % n := Nat.modAddMul (n + a) (k / n) n
    _ = a % n := Nat.addModSelf n a

--| `i + 0` wraps to `i` below `n`.
theorem Nat.cycleZero ∀ (i n: Nat) (h: i < n): (i + 0) % n = i := Nat.modSmall i n h

--| A whole turn from `i` is `i`.
theorem Nat.cycleFull ∀ (i n: Nat) (h: i < n): (i + n) % n = i := calc (i + n) % n
  _ = (n + i) % n := Eq.cong (t => t % n) (Nat.addComm i n)
  _ = i % n := Nat.addModSelf n i
  _ = i := Nat.modSmall i n h

--| `j` places on and then `k` more is `j + k` places on.
theorem Nat.cycleCycle ∀ (i j k n: Nat): ((i + j) % n + k) % n = (i + (j + k)) % n := calc ((i + j) % n + k) % n
  _ = (i + j + k) % n := Nat.modAddMod (i + j) k n
  _ = (i + (j + k)) % n := Eq.cong (t => t % n) (Nat.addAssoc i j k)

--| `k` places on and then `n - k % n` more is back at the start.
theorem Nat.cycleBackAfter ∀ (i k n: Nat) (ok: n ≠ 0) (h: i < n): ((i + k) % n + (n - k % n)) % n = i :=
  calc ((i + k) % n + (n - k % n)) % n
    _ = (i + k + (n - k % n)) % n := Nat.modAddMod (i + k) (n - k % n) n
    _ = (i + (n - k % n) + k) % n := Eq.cong (t => t % n) (arithmetic [])
    _ = i % n := Nat.cycleBack i k n ok
    _ = i := Nat.modSmall i n h

--| `n - k % n` places on and then `k` more is back at the start.
theorem Nat.cycleAfterBack ∀ (i k n: Nat) (ok: n ≠ 0) (h: i < n): ((i + (n - k % n)) % n + k) % n = i :=
  calc ((i + (n - k % n)) % n + k) % n
    _ = (i + (n - k % n) + k) % n := Nat.modAddMod (i + (n - k % n)) k n
    _ = i % n := Nat.cycleBack i k n ok
    _ = i := Nat.modSmall i n h

--| `k % n` places on is `k` places on.
theorem Nat.cycleMod ∀ (i k n: Nat): (i + k % n) % n = (i + k) % n := Nat.addModMod i k n

-- The same facts for the places of a type: `index` numbers its values below
-- `n`, `at` reads a number back (anything at or past `n` is some value), and
-- `step c k` is `at ((index c + k) % n)`. `T.after` of an enumeration is that.

--| Stepping `k` places on has index `(index c + k) % n`.
theorem Nat.cycleIndex ∀ (index: a → Nat) (at: Nat → a) (n: Nat)
    (ok: n ≠ 0)
    (indexAt: ∀ (i: Nat) (h: i < n) => index (at i) = i)
    (c: a) (k: Nat):
    index (at ((index c + k) % n)) = (index c + k) % n :=
  indexAt ((index c + k) % n) (Nat.modLess (index c + k) n ok)

--| A whole turn is no step.
theorem Nat.cycleCount ∀ (index: a → Nat) (at: Nat → a) (n: Nat)
    (lt: ∀ (c: a) => index c < n)
    (atIndex: ∀ (c: a) => at (index c) = c) (c: a):
    at ((index c + n) % n) = c :=
  Eq.trans (Eq.cong at (Nat.cycleFull (index c) n (lt c))) (atIndex c)

--| Stepping 0 places is no step.
theorem Nat.cycleNone ∀ (index: a → Nat) (at: Nat → a) (n: Nat)
    (lt: ∀ (c: a) => index c < n)
    (atIndex: ∀ (c: a) => at (index c) = c) (c: a):
    at ((index c + 0) % n) = c :=
  Eq.trans (Eq.cong at (Nat.cycleZero (index c) n (lt c))) (atIndex c)

--| Two steps are one step of the total.
theorem Nat.cycleTwice ∀ (index: a → Nat) (at: Nat → a) (n: Nat)
    (ok: n ≠ 0)
    (indexAt: ∀ (i: Nat) (h: i < n) => index (at i) = i)
    (c: a) (j k: Nat):
    at ((index (at ((index c + j) % n)) + k) % n) = at ((index c + (j + k)) % n) :=
  Eq.trans
    (Eq.cong (t => at ((t + k) % n)) (Nat.cycleIndex index at n ok indexAt c j))
    (Eq.cong at (Nat.cycleCycle (index c) j k n))

--| Stepping back what you stepped on is no step.
theorem Nat.cycleBeforeAfter ∀ (index: a → Nat) (at: Nat → a) (n: Nat)
    (ok: n ≠ 0)
    (lt: ∀ (c: a) => index c < n)
    (indexAt: ∀ (i: Nat) (h: i < n) => index (at i) = i)
    (atIndex: ∀ (c: a) => at (index c) = c)
    (c: a) (k: Nat):
    at ((index (at ((index c + k) % n)) + (n - k % n)) % n) = c :=
  calc at ((index (at ((index c + k) % n)) + (n - k % n)) % n)
    _ = at (((index c + k) % n + (n - k % n)) % n) :=
      Eq.cong (t => at ((t + (n - k % n)) % n)) (Nat.cycleIndex index at n ok indexAt c k)
    _ = at (index c) := Eq.cong at (Nat.cycleBackAfter (index c) k n ok (lt c))
    _ = c := atIndex c

--| Stepping on what you stepped back is no step.
theorem Nat.cycleAfterBefore ∀ (index: a → Nat) (at: Nat → a) (n: Nat)
    (ok: n ≠ 0)
    (lt: ∀ (c: a) => index c < n)
    (indexAt: ∀ (i: Nat) (h: i < n) => index (at i) = i)
    (atIndex: ∀ (c: a) => at (index c) = c)
    (c: a) (k: Nat):
    at ((index (at ((index c + (n - k % n)) % n)) + k) % n) = c :=
  calc at ((index (at ((index c + (n - k % n)) % n)) + k) % n)
    _ = at (((index c + (n - k % n)) % n + k) % n) :=
      Eq.cong (t => at ((t + k) % n)) (Nat.cycleIndex index at n ok indexAt c (n - k % n))
    _ = at (index c) := Eq.cong at (Nat.cycleAfterBack (index c) k n ok (lt c))
    _ = c := atIndex c

--| Only `k % n` of a step matters.
theorem Nat.cycleReduce ∀ (index: a → Nat) (at: Nat → a) (n: Nat) (c: a) (k: Nat):
    at ((index c + k % n) % n) = at ((index c + k) % n) :=
  Eq.cong at (Nat.cycleMod (index c) k n)
