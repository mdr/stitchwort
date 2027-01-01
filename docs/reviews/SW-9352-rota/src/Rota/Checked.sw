-- `check` has nothing to say exactly when the rota keeps every rule.
namespace Rota.Checked
import Rota (..)
import Rota.Adding (..)
import Rota.Check (..)
import Rota.Found (..)
import Rota.Proofs (..)
import Rota.Spec (..)
import Std (Eq, List, Nat)

-- Two different members are a pair, one way round or the other.
theorem pairOf ∀ (xs: List a) (one other: a)
    (oneIn: one ∈ xs)
    (otherIn: other ∈ xs)
    (differ: one ≠ other):
    (one, other) ∈ xs.pairs ∨ (other, one) ∈ xs.pairs :=
  match xs with
    | [x, ..rest] =>
      match oneIn, otherIn with
        | Inl a, Inl b => (differ (rewrite <- a, <- b)).impossible
        | Inl a, Inr b => Inl ((List.memPairsCons _ _ _ _).backward (Inl (Eq.flipped a, b)))
        | Inr a, Inl b => Inr ((List.memPairsCons _ _ _ _).backward (Inl (Eq.flipped b, a)))
        | Inr a, Inr b =>
          match pairOf rest one other a b differ with
            | Inl pair => Inl ((List.memPairsCons _ _ _ _).backward (Inr pair))
            | Inr pair => Inr ((List.memPairsCons _ _ _ _).backward (Inr pair))

theorem pairsDiffer ∀ (xs: List a) (once: xs.Distinct) (one other: a) (pair: (one, other) ∈ xs.pairs): one ≠ other :=
  match xs with
    | [x, ..rest] =>
      match (List.memPairsCons _ _ _ _).forward pair with
        | Inl (is, later) => same => once.left (rewrite <- is, same then later)
        | Inr further => pairsDiffer rest once.right one other further

theorem distinctOfPairs ∀ (xs: List a)
    (differ: ∀ (one other: a) => (one, other) ∈ xs.pairs → one ≠ other):
    xs.Distinct :=
  match xs with
    | [] => ()
    | [x, ..rest] =>
      Both
        (again => differ x x ((List.memPairsCons _ _ _ _).backward (Inl (byComputing, again))) byComputing)
        (distinctOfPairs rest (one other pair => differ one other ((List.memPairsCons _ _ _ _).backward (Inr pair))))

theorem guardNone ∀ (c: Bool) (x: a): (if c then Some x else None) = None ↔ c = False := cases c

theorem guardsNone3 ∀ (c d e: Bool) (x: a):
    (if c then if d then if e then Some x else None else None else None) = None ↔ (c = True → d = True → e = False) :=
  cases c, d, e

theorem nightsIff ∀ (limit: Nat) (rota: Rota) (person: Person):
    tooManyInRow limit (nightsOf (rota.shiftsOf person)) = False
      ↔ (∀ (first: Nat) => ∃ (later: Nat) => later ≤ limit ∧ ¬WorksNight rota person (first + later)) :=
  {
    forward = few first =>
      let (later, near, off) := freeNight limit _ few first
      (later, near, (on => off ((worksNightIff rota person _).forward on))),
    backward = free =>
      notTrue (yes =>
        let (first, _, all) := yes.read
        let (later, near, off) := free first
        let night := (all.read (first + later) (List.memRangeOf _ _ _ (arithmetic, arithmetic))).read
        off ((worksNightIff rota person _).backward night))
  }

theorem outside ∀ [problem: Problem] (rota: Rota)
    (known: ∀ (duty ∈ rota) => duty.person ∈ problem.people) (person: Person)
    (out: person ∉ problem.people):
    rota.shiftsOf person = [] :=
  match none: rota.shiftsOf person with
    | [] => byComputing
    | [shift, .._] =>
      let (duty, isIn, who, _) := (memShiftsOf rota person shift).forward (rewrite none then Inl byComputing)
      (out (rewrite <- who then known duty isIn)).impossible

theorem checkExact ∀ (problem: Problem) (rota: Rota)
    (known: ∀ (duty ∈ rota) => duty.shift ∈ problem.shifts ∧ duty.person ∈ problem.people):
    (problem.broken rota).isEmpty ↔ Keeps problem rota :=
  {
    forward = none =>
      let (a, b) := (emptyParts _ _).forward none
      let (c, d) := (emptyParts _ _).forward b
      let (e, f) := (emptyParts _ _).forward d
      let (g, h) := (emptyParts _ _).forward f
      let (i, j) := (emptyParts _ _).forward h
      let (k, l) := (emptyParts _ _).forward j
      let (m, n) := (emptyParts _ _).forward l
      -- A person outside the problem works no shift.
      let idle: ∀ (person: Person) => person ∉ problem.people → rota.shiftsOf person = [] :=
        outside rota (duty isIn => (known duty isIn).right)
      {
        filled = shift isIn => ((guardNone _ _).forward ((filterMapEmpty _ _).forward a shift isIn)).read,
        allowed = {
          known,
          once = distinctOfPairs rota (one other pair =>
            ((guardNone _ _).forward ((filterMapEmpty _ _).forward c (one, other) pair)).read),
          skilled = duty isIn => ((guardNone _ _).forward ((filterMapEmpty _ _).forward e duty isIn)).read,
          present = duty isIn => ((guardNone _ _).forward ((filterMapEmpty _ _).forward g duty isIn)).read,
          notTooMany = person =>
            if isIn: person ∈ problem.people then
              let fine := ((guardNone _ _).forward ((filterMapEmpty _ _).forward i person isIn)).read
              fine
            else (rewrite idle person isIn then arithmetic),
          rested = one oneIn other otherIn same differ =>
            match pairOf rota one other oneIn otherIn (is => differ (rewrite is)) with
              | Inl pair =>
                let fine := (guardsNone3 _ _ _ _).forward ((filterMapEmpty _ _).forward k (one, other) pair) same differ
                (restedIff one.shift other.shift problem.rules.restHours).forward fine.read
              | Inr pair =>
                let fine :=
                  (guardsNone3 _ _ _ _).forward
                    ((filterMapEmpty _ _).forward k (other, one) pair)
                    (Eq.flipped same)
                    (is => differ (rewrite is))
                restedSym _ _ _ ((restedIff other.shift one.shift problem.rules.restHours).forward fine.read),
          nights = person =>
            let few: tooManyInRow problem.rules.nightsInRow (nightsOf (rota.shiftsOf person)) = False :=
              if isIn: person ∈ problem.people then (guardNone _ _).forward ((filterMapEmpty _ _).forward m person isIn)
              else (rewrite idle person isIn)
            (nightsIff _ rota person).forward few,
          apart = one oneIn other otherIn differ overlap =>
            apart =>
              match pairOf rota one other oneIn otherIn differ with
                | Inl pair =>
                  let fine :=
                    (guardsNone _ _ _).forward
                      ((filterMapEmpty _ _).forward n (one, other) pair)
                      ((overlapIff one.shift other.shift).backward overlap)
                  let not := (apartIff problem.rules one.person other.person).backward apart
                  (rewrite not at fine then cases)
                | Inr pair =>
                  let fine :=
                    (guardsNone _ _ _).forward
                      ((filterMapEmpty _ _).forward n (other, one) pair)
                      ((overlapIff other.shift one.shift).backward (overlap.right, overlap.left))
                  let not := (apartIff problem.rules other.person one.person).backward (keptApartSym _ _ _ apart)
                  (rewrite not at fine then cases)
        }
      },
    backward = keeps =>
      let ok := keeps.allowed
      (emptyParts _ _).backward
        (Both
          ((filterMapEmpty _ _).backward (shift isIn =>
            (guardNone _ _).backward (notTrue (off => off.read (keeps.filled shift isIn)))))
          ((emptyParts _ _).backward
            (Both
              ((filterMapEmpty _ _).backward (match
                | (one, other) => pair =>
                  (guardNone _ _).backward (notTrue (same => pairsDiffer rota ok.once one other pair same.read))))
              ((emptyParts _ _).backward
                (Both
                  ((filterMapEmpty _ _).backward (duty isIn =>
                    (guardNone _ _).backward (notFalse (ok.skilled duty isIn))))
                  ((emptyParts _ _).backward
                    (Both
                      ((filterMapEmpty _ _).backward (duty isIn =>
                        (guardNone _ _).backward (notTrue (off => ok.present duty isIn off.read))))
                      ((emptyParts _ _).backward
                        (Both
                          ((filterMapEmpty _ _).backward (person isIn =>
                            (guardNone _ _).backward (notTrue (many => arithmetic [ok.notTooMany person]))))
                          ((emptyParts _ _).backward
                            (Both
                              ((filterMapEmpty _ _).backward (match
                                | (one, other) => pair =>
                                  (guardsNone3 _ _ _ _).backward (same differ =>
                                    let (oneIn, otherIn) := List.memPairs _ _ pair
                                    notFalse
                                      ((restedIff one.shift other.shift problem.rules.restHours).backward
                                        (ok.rested one oneIn other otherIn same.read differ.read)))))
                              ((emptyParts _ _).backward
                                (Both
                                  ((filterMapEmpty _ _).backward (person isIn =>
                                    (guardNone _ _).backward ((nightsIff _ rota person).backward (ok.nights person))))
                                  ((filterMapEmpty _ _).backward (match
                                    | (one, other) => pair =>
                                      (guardsNone _ _ _).backward (overlap =>
                                        notTrue (apart =>
                                          let (oneIn, otherIn) := List.memPairs _ _ pair
                                          ok.apart one oneIn other otherIn
                                            (pairsDiffer rota ok.once one other pair)
                                            ((overlapIff one.shift other.shift).forward overlap)
                                            ((apartIff problem.rules one.person other.person).forward
                                                apart))))))))))))))))))
  }
