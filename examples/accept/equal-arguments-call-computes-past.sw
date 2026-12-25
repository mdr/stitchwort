-- A law's call stops at the list it leaves out, `refusal ?xs`, where the
-- program's call, whose list is known, computes on to `settle`: the two
-- unfoldings never meet, but the arguments say what `?xs` is (SW-8337).

def refusal (xs: List Nat): Option Nat := if xs.any (x => x == 0) then Some 0 else None

def settle (n: Nat): Option Nat := match n with
  | 0 => None
  | Succ k => Some k

def picked (xs: List Nat) (n: Nat): Option Nat := match refusal xs with
  | Some x => Some x
  | None => settle n

theorem law ∀ [xs: List Nat] (n m: Nat) (ran: picked xs n = Some m): m + 0 = m := byComputing

theorem plainCall ∀ (n m: Nat) (ran: picked [1, 2] n = Some m): m + 0 = m := law n m ran

-- The same where the call is a field of one, and where the program has its
-- own name for the record, or a name for that.
type Step = { run: Nat → Option Nat, size: Nat }

def step (xs: List Nat): Step := { run = n => picked xs n, size = xs.length }

theorem stepLaw ∀ [xs: List Nat] (n m: Nat) (ran: (step xs).run n = Some m): m + 0 = m := byComputing

def mine: Step := step [1, 2]

def mineToo: Step := mine

theorem fieldOfCall ∀ (n m: Nat) (ran: (step [1, 2]).run n = Some m): m + 0 = m := stepLaw n m ran

theorem named ∀ (n m: Nat) (ran: mine.run n = Some m): m + 0 = m := stepLaw n m ran

theorem namedTwice ∀ (n m: Nat) (ran: mineToo.run n = Some m): m + 0 = m := stepLaw n m ran
