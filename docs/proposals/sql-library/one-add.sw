-- SW-8024, a model of `Sql.Add db a` checked before anything is built:
-- the meaning of an add whose answer is everything the database made,
-- and the chain of two adds. Only the meaning is here (what is sent is
-- in `one-add.md` beside this file). `Add` stands for `Sql.Add`.

import Std (Sql, Bool)

--| An add that answers `a`: a number for one insert, a pair for a chain.
--| The fields are `Sql.Add`'s of today with `a` where the number was;
--| `choose` is `above` with the gap given.
type Add (db: Type) (a: Type) = {
  fresh: db → a → Bool,
  apply: a → db → Result db Sql.Clash,
  choose: Nat → db → a,
  chosenFresh: ∀ (state: db) (gap: Nat) => fresh state (choose gap state) = True,
  does: a → db → db,
  saves: ∀ (made: a) (state after: db) => apply made state = Ok after → after = does made state
}

--| `Sql.Add.Allows`, unchanged but for the answer's type.
def Add.Allows (add: Add db a) (state: db): (outcome: Result (a, db) Sql.Clash) → Prop
  | Ok saved => add.fresh state saved.fst = True ∧ add.apply saved.fst state = Ok saved.snd
  | Err clash => ∃ (made: a) => add.fresh state made = True ∧ add.apply made state = Err clash

--| Whether the second add's answer is fresh once the first is done; true
--| when the first is refused, since nothing is then added.
def Add.freshNext (add: Add db a) (next: a → Add db b) (state: db) (made: (a, b)): Bool :=
  match add.apply made.fst state with
    | Ok middle => (next made.fst).fresh middle made.snd
    | Err _ => True

--| The model's choice for a chain: the first's, then the second's on what
--| the first left.
def Add.chooseNext (add: Add db a) (next: a → Add db b) (gap: Nat) (state: db): (a, b) :=
  match add.apply (add.choose gap state) state with
    | Ok middle => (add.choose gap state, (next (add.choose gap state)).choose gap middle)
    | Err _ => (add.choose gap state, (next (add.choose gap state)).choose gap state)

--| An add, then an add that uses what the first made, in one
--| transaction. It answers both.
def Add.thenAdd (add: Add db a) (next: a → Add db b): Add db (a, b) := {
  fresh = state made => add.fresh state made.fst && add.freshNext next state made,
  apply = made state => (add.apply made.fst state).flatMap ((next made.fst).apply made.snd),
  choose = add.chooseNext next,
  chosenFresh = state gap =>
    match did: add.apply (add.choose gap state) state with
      | Ok middle => rewrite add.chosenFresh state gap, did then (next (add.choose gap state)).chosenFresh middle gap
      | Err _ => rewrite add.chosenFresh state gap, did then byComputing,
  does = made state => (next made.fst).does made.snd (add.does made.fst state),
  saves = made state after saved =>
    match did: add.apply made.fst state with
      | Ok middle =>
        rewrite <- add.saves made.fst state middle did then (next made.fst).saves made.snd middle after saved
}

--| `Sql.Add.savedIs` stands for a chain as for one add: one rewrite, and
--| the goal is about the tables as both adds changed them.
theorem Add.savedIs ∀ (add: Add db a) (state: db) (made: a) (after: db) (allowed: add.Allows state (Ok (made, after))):
    after = add.does made state :=
  add.saves made state after allowed.right

--| A chain is saved only if each add was: the first on the state before,
--| the second on what the first left, each with an answer fresh where it
--| was made.
theorem Add.thenAddSaved ∀ (add: Add db a) (next: a → Add db b) (state after: db) (first: a)
    (second: b) (allowed: (add.thenAdd next).Allows state (Ok ((first, second), after))):
    ∃ (middle: db) => add.Allows state (Ok (first, middle)) ∧ (next first).Allows middle (Ok (second, after)) :=
  let fresh: (add.fresh state first && add.freshNext next state (first, second)) = True := allowed.left
  let saved: (add.apply first state).flatMap ((next first).apply second) = Ok after := allowed.right
  match did: add.apply first state with
    | Ok middle =>
      let both := (Bool.andReads _ _).forward fresh
      let right: add.freshNext next state (first, second) = True := both.right
      let later: (next first).fresh middle second = True := rewrite did at right then right
      Witness middle (Both (Both both.left byComputing) (Both later saved))
