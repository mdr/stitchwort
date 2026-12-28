-- What is proved of folding case: `Char.unfoldCase` gives exactly the other
-- characters that fold to one, and a folded text's characters are folded.
--
-- Both are facts about the table, `Char.foldRuns`. That its runs are in order
-- and don't overlap, and that none takes a number to one that is folded in
-- turn, is found by computing, run against run (5 million steps; character by
-- character it takes over 250 million). The rest is about any such runs where it
-- can be, since a goal with the 209 of the table in it is slow to work on.

--| The run `(first, last, step, start)` of [`Char.foldRuns`] takes `number` to
--| `folded`.
type Char.Folding.ByRun (first last step start number folded: Nat): Prop = {
  from: first ≤ number,
  upTo: number ≤ last,
  onStep: (number - first) % step = 0,
  is: folded = start + (number - first)
}

--| One of the runs takes `number` to `folded`.
def Char.Folding.ByRuns (runs: List (Nat, Nat, Nat, Nat)) (number folded: Nat): Prop :=
  ∃ (first last step start: Nat) => (first, last, step, start) ∈ runs
    ∧ Char.Folding.ByRun first last step start number folded

--| Whether the runs are in order and don't overlap, the first of them from
--| `least` on.
def Char.Folding.runsInOrder (least: Nat): (runs: List (Nat, Nat, Nat, Nat)) → Bool
  | [] => True
  | [(first, last, _, _), ..rest] => least ≤ first ∧ first ≤ last ∧ Char.Folding.runsInOrder (last + 1) rest

theorem Char.Folding.runInOrder ∀ (least: Nat) (runs: List (Nat, Nat, Nat, Nat))
    (ordered: Char.Folding.runsInOrder least runs) (first last step start: Nat)
    (isRun: (first, last, step, start) ∈ runs):
    least ≤ first ∧ first ≤ last :=
  match runs, isRun with
    | [run, ..rest], Inl same =>
      let (low, order, _) := (rewrite same at ordered then ordered).read
      (low, order)
    | [(_, before, _, _), ..rest], Inr later =>
      let (low, order, more) := ordered.read
      let (from, upTo) := Char.Folding.runInOrder (before + 1) rest more first last step start later
      (arithmetic, upTo)

--| What a run takes a number to is what [`Char.foldNumber`] finds, as the runs
--| are in order.
theorem Char.Folding.numberOfRun ∀ (least number folded: Nat)
    (runs: List (Nat, Nat, Nat, Nat)) (ordered: Char.Folding.runsInOrder least runs)
    (folds: Char.Folding.ByRuns runs number folded):
    Char.foldNumber number runs = folded :=
  let (first, last, step, start, isRun, { from, upTo, onStep, is }) := folds
  match runs, isRun with
    | [run, ..rest], Inl same =>
      let notBefore: (number < first) = False := arithmetic
      let within: (number ≤ last) = True := arithmetic
      rewrite same, is, notBefore, within, onStep
    | [(before, end, _, _), ..rest], Inr later =>
      let (_, order, more) := ordered.read
      let (above, _) := Char.Folding.runInOrder (end + 1) rest more first last step start later
      let notBefore: (number < before) = False := arithmetic
      let past: (number ≤ end) = False := arithmetic
      rewrite notBefore, past then
        Char.Folding.numberOfRun (end + 1) number folded rest more (
          first,
          last,
          step,
          start,
          later,
          { from, upTo, onStep, is }
        )

--| [`Char.foldNumber`] leaves a number alone or gives what a run takes it to.
theorem Char.Folding.numberSome ∀ (number: Nat) (runs: List (Nat, Nat, Nat, Nat)):
    Char.foldNumber number runs = number ∨ Char.Folding.ByRuns runs number (Char.foldNumber number runs) :=
  match runs with
    | [] => Inl byComputing
    | [(first, last, step, start), ..rest] =>
      match before: number < first with
        | True => Inl byComputing
        | False =>
          match inRun: number ≤ last && (number - first) % step == 0 with
            | True =>
              let (upTo, onStep) := inRun.read
              Inr (
                first,
                last,
                step,
                start,
                Inl byComputing,
                { from = arithmetic, upTo, onStep = onStep.read, is = byComputing }
              )
            | False =>
              match Char.Folding.numberSome number rest with
                | Inl same => Inl same
                | Inr (first1, last1, step1, start1, isRun, folds) =>
                  Inr (first1, last1, step1, start1, Inr isRun, folds)

--| Whether the numbers from `start` to `end`, by `step`, are none that the run
--| takes: they are before it or after it, or between its numbers, both going
--| by twos.
def Char.Folding.apartFromRun (start end step: Nat): (run: (Nat, Nat, Nat, Nat)) → Bool
  | (first, last, by, _) =>
    end < first
      || last < start
      || ((step == 2 || start == end) && (by == 2 || first == last) && (start + first) % 2 == 1)

--| Whether the run takes no number to itself, and none to a number that one of
--| the runs takes.
def Char.Folding.runSettles (runs: List (Nat, Nat, Nat, Nat)): (run: (Nat, Nat, Nat, Nat)) → Bool
  | (first, last, step, start) =>
    first != start && runs.all (Char.Folding.apartFromRun start (start + (last - first)) step)

theorem Char.Folding.evenPlace ∀ (first last step number: Nat)
    (from: first ≤ number)
    (upTo: number ≤ last)
    (onStep: (number - first) % step = 0)
    (byTwo: step == 2 ∨ first == last):
    (number - first) % 2 = 0 :=
  match byTwo with
    | Inl two => rewrite two.read at onStep then onStep
    | Inr one => arithmetic [one.read]

--| What a run takes a number to is another number, and one that is left alone.
theorem Char.Folding.numberSettles ∀ (number folded: Nat)
    (runs: List (Nat, Nat, Nat, Nat)) (settle: runs.all (Char.Folding.runSettles runs))
    (folds: Char.Folding.ByRuns runs number folded):
    number ≠ folded ∧ Char.foldNumber folded runs = folded :=
  let (first, last, step, start, isRun, { from, upTo, onStep, is }) := folds
  let (moves, apart) := (List.allMember _ runs settle _ isRun).read
  match Char.Folding.numberSome folded runs with
    | Inl same => (arithmetic, same)
    | Inr (first1, last1, step1, start1, isRun1, { from = from1, upTo = upTo1, onStep = onStep1, .. }) =>
      match (apart.read _ isRun1).read with
        | Inl before => arithmetic
        | Inr (Inl after) => arithmetic
        | Inr (Inr (byTwo, byTwo1, odd)) =>
          let place: folded - start = number - first := arithmetic
          let even :=
            Char.Folding.evenPlace start
              (start + (last - first))
              step
              folded
              arithmetic
              arithmetic
              (rewrite place then onStep)
              byTwo.read
          let even1 := Char.Folding.evenPlace first1 last1 step1 folded from1 upTo1 onStep1 byTwo1.read
          arithmetic

--| The table's runs are in order, and nothing is folded twice.
theorem Char.Folding.tableInOrder: Char.Folding.runsInOrder 0 Char.foldRuns := byComputing

theorem Char.Folding.tableSettles: Char.foldRuns.all (Char.Folding.runSettles Char.foldRuns) = True := byComputing

--| The table's first run is A to Z, and the next starts after ASCII.
theorem Char.Folding.numberAscii ∀ (number: Nat) (runs rest: List (Nat, Nat, Nat, Nat))
    (starts: runs = [(65, 90, 1, 97), (181, 181, 1, 956), ..rest])
    (ascii: number < 128):
    Char.foldNumber number runs = (if 65 ≤ number ∧ number ≤ 90 then number + 32 else number) :=
  rewrite starts then cases

theorem Char.Folding.asciiLower ∀ (char: Char):
    char.toAsciiLower
      = (Char.fromNat (if 65 ≤ char.toNat ∧ char.toNat ≤ 90 then char.toNat + 32 else char.toNat)).getOrElse char :=
  let isUpper: char.isAsciiUppercase = (65 ≤ char.toNat && char.toNat ≤ 90) := cases
  match upper: char.isAsciiUppercase with
    | True =>
      rewrite <- isUpper then
        match Char.fromNat (char.toNat + 32) with
          | Some _ | None => byComputing
    | False => rewrite <- isUpper, Char.fromNatToNat char

--| The table's answer is [`Char.foldCase`]'s, for ASCII too, which it doesn't
--| look up there.

theorem Char.Folding.tableIs ∀ (char: Char):
    char.foldCase = (Char.fromNat (Char.foldNumber char.toNat Char.foldRuns)).getOrElse char :=
  match ascii: char.toNat < 128 with
    | False => byComputing
    | True =>
      let folded := Char.Folding.numberAscii char.toNat Char.foldRuns _ byComputing ascii
      Eq.trans (Char.Folding.asciiLower char) (Eq.cong (code => (Char.fromNat code).getOrElse char) folded.flipped)

--| [`Char.unfoldCase`] over any runs.
def Char.Folding.unfoldedBy (folded: Nat): (run: (Nat, Nat, Nat, Nat)) → Option Char
  | (first, last, step, start) =>
    let past := folded - start
    if start ≤ folded ∧ past ≤ last - first ∧ past % step == 0 then Char.fromNat (first + past) else None

theorem Char.Folding.unfoldedIs ∀ (folded: Nat) (other: Char)
    (runs: List (Nat, Nat, Nat, Nat)) (ordered: Char.Folding.runsInOrder 0 runs):
    other ∈ runs.filterMap (Char.Folding.unfoldedBy folded) ↔ Char.Folding.ByRuns runs other.toNat folded :=
  {
    forward = isOther =>
      let ((first, last, step, start), isRun, gives) := (List.memFilterMap _ other runs).forward isOther
      let (_, order) := Char.Folding.runInOrder 0 runs ordered first last step start isRun
      match taken: start ≤ folded && folded - start ≤ last - first && (folded - start) % step == 0 with
        | True =>
          let (above, within, onStep) := taken.read
          let code: other.toNat = first + (folded - start) := Char.toNatOfFromNat _ other gives
          let place: other.toNat - first = folded - start := arithmetic
          (
            first,
            last,
            step,
            start,
            isRun,
            { from = arithmetic, upTo = arithmetic, onStep = rewrite place then onStep.read, is = arithmetic }
          ),
    backward = (first, last, step, start, isRun, { from, upTo, onStep, is }) =>
      let place: folded - start = other.toNat - first := arithmetic
      let above: (start ≤ folded) = True := arithmetic
      let within: (other.toNat - first ≤ last - first) = True := arithmetic
      let code: first + (other.toNat - first) = other.toNat := arithmetic
      List.memFilterMapIntro _
        (first, last, step, start)
        other
        runs
        isRun
        (rewrite above, place, within, onStep, code, Char.fromNatToNat other)
  }

theorem Char.Folding.codeOfFolded ∀ (code: Nat) (char folded: Char)
    (is: (Char.fromNat code).getOrElse char = folded)
    (moves: char ≠ folded):
    code = folded.toNat :=
  match gives: Char.fromNat code with
    | Some _ => Eq.trans (Char.toNatOfFromNat code _ gives).flipped (Eq.cong Char.toNat is)
    | None => Void.impossible (moves is)

--| A character that folds to another is folded by a run of the table.
theorem Char.Folding.foldsByRun ∀ (char folded: Char)
    (is: char.foldCase = folded)
    (moves: char ≠ folded):
    Char.Folding.ByRuns Char.foldRuns char.toNat folded.toNat :=
  let code := Char.Folding.codeOfFolded _ char folded (Eq.trans (Char.Folding.tableIs char).flipped is) moves
  match Char.Folding.numberSome char.toNat Char.foldRuns with
    | Inl same => Void.impossible (moves (Char.ext char folded (Eq.trans same.flipped code)))
    | Inr folds => rewrite code at folds then folds

--| [`Char.unfoldCase`] gives exactly the other characters that fold to one.
theorem Char.unfoldCaseIs ∀ (char other: Char): other ∈ char.unfoldCase ↔ other ≠ char ∧ other.foldCase = char :=
  let unfolded := Char.Folding.unfoldedIs char.toNat other Char.foldRuns Char.Folding.tableInOrder
  {
    forward = isOther =>
      let folds := unfolded.forward isOther
      let (moves, _) := Char.Folding.numberSettles _ _ Char.foldRuns Char.Folding.tableSettles folds
      let number := Char.Folding.numberOfRun 0 _ _ Char.foldRuns Char.Folding.tableInOrder folds
      (same => moves (Eq.cong Char.toNat same), rewrite Char.Folding.tableIs other, number, Char.fromNatToNat char),
    backward = (moves, is) => unfolded.backward (Char.Folding.foldsByRun other char is moves)
  }

--| A folded character is its own fold.
theorem Char.foldCaseTwice ∀ (char: Char): char.foldCase.foldCase = char.foldCase :=
  if same: char = char.foldCase then (Eq.cong Char.foldCase same).flipped
  else
    let folds := Char.Folding.foldsByRun char _ byComputing same
    let (_, settled) := Char.Folding.numberSettles _ _ Char.foldRuns Char.Folding.tableSettles folds
    calc char.foldCase.foldCase
      _ = (Char.fromNat (Char.foldNumber char.foldCase.toNat Char.foldRuns)).getOrElse char.foldCase :=
        Char.Folding.tableIs char.foldCase
      _ = (Char.fromNat char.foldCase.toNat).getOrElse char.foldCase :=
        Eq.cong (code => (Char.fromNat code).getOrElse char.foldCase) settled
      _ = char.foldCase := Eq.cong (.getOrElse char.foldCase) (Char.fromNatToNat char.foldCase)

--| A folded text's characters are folded already.
theorem Text.foldCaseSettled ∀ (part: Text) (char: Char) (isIn: char ∈ part.foldCase.toList): char.foldCase = char :=
  let (from, _, is) := List.memMapElim Char.foldCase char part.toList isIn
  calc char.foldCase
    _ = from.foldCase.foldCase := Eq.cong Char.foldCase is.flipped
    _ = from.foldCase := Char.foldCaseTwice from
    _ = char := is
