-- `arithmetic` on types that hold one `Nat` or `Int`: the library's `Date`,
-- `Instant` and `Duration`, and a program's own. `<`, `≤`, `=` and `≠`
-- between two of them are read as the same between their numbers.
import Std (Date, Duration, Instant, Nat)

theorem fewerDays ∀ (date later: Date) (h: date < later): date.days < later.days := arithmetic
theorem noMoreDays ∀ (date later: Date) (h: date ≤ later): date.days ≤ later.days := arithmetic
theorem before ∀ (a b c: Date) (h: a < b) (k: b ≤ c): a < c := arithmetic
theorem noLater ∀ (a b c: Date) (h: a < b) (k: b ≤ c): a ≤ c := arithmetic
theorem nextDay ∀ (date later: Date) (h: date ≤ later): date < later.addDays 1 := arithmetic

-- What is refuted, and equations both ways.
theorem notBefore ∀ (a b: Date) (h: ¬(a < b)): b ≤ a := arithmetic
theorem notUpTo ∀ (a b: Date) (h: ¬(a ≤ b)): b < a := arithmetic
theorem refutes ∀ (a b: Date) (h: a < b): ¬(b ≤ a) := arithmetic
theorem sameDate ∀ (a b: Date) (h: a ≤ b) (k: b ≤ a): a = b := arithmetic
theorem otherDate ∀ (a b: Date) (h: a ≤ b) (k: a ≠ b): a < b := arithmetic
theorem apart ∀ (a b: Date) (h: a < b): a ≠ b := arithmetic
theorem fromSame ∀ (a b c: Date) (h: a = b) (k: b < c): a < c := arithmetic

-- A loan is late, a hold has run out.
def isLate (due today: Date): Bool := due < today

theorem staysLate ∀ (due today later: Date)
    (late: isLate due today = True)
    (h: today ≤ later):
    isLate due later = True :=
  arithmetic

def isFree (due today: Date): Bool := today ≤ due

theorem notFree ∀ (due today: Date) (late: isLate due today = True): isFree due today = False := arithmetic

theorem ranOut ∀ (now until later: Instant) (over: until ≤ now) (h: now < later): ¬(later < until) := arithmetic

-- `instant.plus length` is `length.micros` more.
theorem onwards ∀ (instant: Instant) (length: Duration): instant ≤ instant.plus length := arithmetic
theorem longer ∀ (instant: Instant) (short long: Duration) (h: short < long): instant.plus short < instant.plus long :=
  arithmetic

-- A program's own type, with nothing said about it.
type Metres = { count: Nat }

theorem further ∀ (a b c: Metres) (h: a < b) (k: b ≤ c): a < c := arithmetic
theorem sameLength ∀ (a b: Metres) (h: a ≤ b) (k: b ≤ a): a = b := arithmetic
theorem positive ∀ (a b: Metres) (h: a < b): b ≠ { count = 0 } := arithmetic

def isShorter (a b: Metres): Bool := a < b && b ≤ { count = 9 }

theorem small ∀ (a b: Metres) (h: isShorter a b = True): a.count < 9 := arithmetic
