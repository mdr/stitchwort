-- expect-error: E-TYPE-MISMATCH
-- `ran` says `?xs` is `[1, 2]` by the calls' arguments, but `same` then
-- needs another: the error is the first one, at `ran`, as it is where equal
-- arguments aren't tried (SW-8337).

def refusal (xs: List Nat): Option Nat := if xs.any (x => x == 0) then Some 0 else None

def settle (n: Nat): Option Nat := match n with
  | 0 => None
  | Succ k => Some k

def picked (xs: List Nat) (n: Nat): Option Nat := match refusal xs with
  | Some x => Some x
  | None => settle n

theorem law ∀ [xs: List Nat] (n m: Nat) (ran: picked xs n = Some m) (same: xs.length = 3): m + 0 = m := byComputing

theorem other ∀ (n m: Nat) (three: [1, 2, 4].length = 3) (ran: picked [1, 2] n = Some m): m + 0 = m := law n m ran three
