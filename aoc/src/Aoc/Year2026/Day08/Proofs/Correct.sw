--| Both parts are correct: the fast lookup's letters are the letters of the one text the
--| spec describes.

namespace Aoc.Year2026.Day08.Proofs
import Aoc.Year2026.Day08 (..)
import Std (Char, Eq, List, Nat, Option, Stream, Text, Void)

theorem Seed.lengthGrows ∀ (seed: Seed) (before: Nat):
    seed.lengthAfter (Succ before) = seed.lengthAfter before + Succ before :=
  byComputing

--| Step N copies from letters already there: after N - 1 steps the text reaches past 2N - 2.
theorem Seed.copiesFromBefore ∀ (seed: Seed) (steps: Nat): 2 * steps + 1 ≤ seed.lengthAfter steps := match steps with
  | Zero =>
    let start: seed.lengthAfter 0 = seed.letters.length := byComputing
    arithmetic [start, seed.long]
  | Succ Zero =>
    let one: seed.lengthAfter 1 = seed.letters.length + 1 := byComputing
    arithmetic [one, seed.long]
  | Succ (Succ before) => arithmetic [Seed.copiesFromBefore seed (Succ before), Seed.lengthGrows seed (Succ before)]

--| One more step adds the copied letters, read from the text so far.
theorem Extends.takeNext ∀ (seed: Seed) (text: Stream Char)
    (extends: Extends seed text) (before: Nat):
    text.take (seed.lengthAfter (Succ before))
      = text.take (seed.lengthAfter before)
        ++ ((text.take (seed.lengthAfter before)).slice before (2 * before + 1)).reverse :=
  let grown: seed.lengthAfter before ≤ seed.lengthAfter (Succ before) := arithmetic [Seed.lengthGrows seed before]
  let copied: text.slice (seed.lengthAfter before) (seed.lengthAfter (Succ before))
    = (text.slice before (2 * before + 1)).reverse :=
    extends.copies (Succ before) (arithmetic [])
  rewrite Stream.takeSlice text (seed.lengthAfter before) (seed.lengthAfter (Succ before)) grown,
      copied,
      Stream.sliceTake text before (2 * before + 1) (seed.lengthAfter before) (Seed.copiesFromBefore seed before)

theorem Seed.extendsAgree ∀ (seed: Seed) (s t: Stream Char)
    (sExtends: Extends seed s)
    (tExtends: Extends seed t) (steps: Nat):
    s.take (seed.lengthAfter steps) = t.take (seed.lengthAfter steps) :=
  match steps with
    | Zero => sExtends.starts.trans tExtends.starts.flipped
    | Succ before =>
      rewrite Extends.takeNext seed s sExtends before,
          Extends.takeNext seed t tExtends before,
          Seed.extendsAgree seed s t sExtends tExtends before

--| Only one text fits the spec. By induction on the steps: the text after each step is
--| determined by the text before it, since every step copies from letters already there.
theorem Seed.extendsUnique ∀ (seed: Seed) (s t: Stream Char)
    (sExtends: Extends seed s)
    (tExtends: Extends seed t):
    s = t :=
  Stream.ext s t (position =>
    let agree := Seed.extendsAgree seed s t sExtends tExtends position
    let reached: position < seed.lengthAfter position := arithmetic [Seed.copiesFromBefore seed position]
    Option.someInjective
      (calc Some (s.at position)
        _ = (s.take (seed.lengthAfter position)).get position :=
          (Stream.takeGet s (seed.lengthAfter position) position reached).flipped
        _ = (t.take (seed.lengthAfter position)).get position := rewrite agree
        _ = Some (t.at position) := Stream.takeGet t (seed.lengthAfter position) position reached))

theorem Seed.lengthAfterTwice ∀ (seed: Seed) (steps: Nat):
    2 * seed.lengthAfter steps = 2 * seed.letters.length + steps * (steps + 1) :=
  match steps with
    | Zero =>
      let start: seed.lengthAfter 0 = seed.letters.length := byComputing
      arithmetic [start]
    | Succ before =>
      let expanded: Succ before * (Succ before + 1) = before * (before + 1) + 2 * before + 2 := algebra []
      arithmetic [Seed.lengthAfterTwice seed before, Seed.lengthGrows seed before, expanded]

theorem Seed.addedBy ∀ (seed: Seed) (steps: Nat):
    steps * (steps + 1) / 2 = seed.lengthAfter steps - seed.letters.length :=
  let twice := Seed.lengthAfterTwice seed steps
  Nat.divUnique
    (steps * (steps + 1))
    2
    (seed.lengthAfter steps - seed.letters.length)
    0
    (arithmetic [])
    (arithmetic [twice])

--| `partsBefore` finds the part an offset falls in: an offset `within` letters into part
--| `parts + 1` has `8 * offset + 1` between the squares of `2 * parts + 1` and
--| `2 * parts + 3`, so its root, less one and halved, is `parts`.
theorem partsBeforeFinds ∀ (offset parts within: Nat)
    (twice: 2 * offset = parts * (parts + 1) + 2 * within)
    (inside: within ≤ parts):
    partsBefore offset = parts :=
  let square: (2 * parts + 1) * (2 * parts + 1) = 4 * (parts * (parts + 1)) + 1 := algebra []
  let next: (2 * parts + 3) * (2 * parts + 3) = 4 * (parts * (parts + 1)) + 8 * parts + 9 := algebra []
  let low := Nat.leSqrt (8 * offset + 1) (2 * parts + 1) (arithmetic [square, twice])
  let high := Nat.sqrtLt (8 * offset + 1) (2 * parts + 3) (arithmetic [next, twice, inside])
  Nat.divUnique
    (Nat.sqrt (8 * offset + 1) - 1)
    2
    parts
    (Nat.sqrt (8 * offset + 1) - 1 - 2 * parts)
    (arithmetic [low, high])
    (arithmetic [low])

theorem Seed.sourceOfCopied ∀ (seed: Seed) (before within: Nat)
    (inside: within ≤ before):
    sourceOf seed.letters.length (seed.lengthAfter before + within) = 2 * before - within :=
  let twice := Seed.lengthAfterTwice seed before
  let found :=
    partsBeforeFinds (seed.lengthAfter before + within - seed.letters.length) before within (arithmetic [twice]) inside
  calc sourceOf seed.letters.length (seed.lengthAfter before + within)
    _ = 2 * partsBefore (seed.lengthAfter before + within - seed.letters.length)
        - (seed.lengthAfter before
          + within
          - seed.letters.length
          - partsBefore (seed.lengthAfter before + within - seed.letters.length)
            * (partsBefore (seed.lengthAfter before + within - seed.letters.length) + 1)
            / 2) := byComputing
    _ = 2 * before - (seed.lengthAfter before + within - seed.letters.length - before * (before + 1) / 2) :=
      rewrite found
    _ = 2 * before - within := rewrite Seed.addedBy seed before then arithmetic [twice]

theorem Seed.letterAtInside ∀ (seed: Seed) (position: Nat)
    (inside: position < seed.letters.length):
    Some (seed.letterAt position) = seed.letters.get position :=
  match induct (seed.letterAt position) with
    | eqIfTrue index fits => (List.getLtGet seed.letters index fits).flipped
    | eqIfFalse _ fits _ => Void.impossible (fits inside)

theorem Seed.letterAtOutside ∀ (seed: Seed) (position: Nat)
    (outside: ¬(position < seed.letters.length)):
    seed.letterAt position = seed.letterAt (sourceOf seed.letters.length position) :=
  match induct (seed.letterAt position) with
    | eqIfTrue _ fits => Void.impossible (outside fits)
    | eqIfFalse _ _ _ => byComputing

theorem Seed.letterAtCopied ∀ (seed: Seed) (before within: Nat)
    (inside: within ≤ before):
    seed.letterAt (seed.lengthAfter before + within) = seed.letterAt (2 * before - within) :=
  let twice := Seed.lengthAfterTwice seed before
  let outside: ¬(seed.lengthAfter before + within < seed.letters.length) := arithmetic [twice]
  rewrite Seed.letterAtOutside seed (seed.lengthAfter before + within) outside,
      Seed.sourceOfCopied seed before within inside

--| The letters the fast lookup gives for step `before + 1` are the copied letters.
theorem Seed.letterAtCopies ∀ (seed: Seed) (before: Nat):
    (Stream.fromFn seed.letterAt).slice (seed.lengthAfter before) (seed.lengthAfter (Succ before))
      = ((Stream.fromFn seed.letterAt).slice before (2 * before + 1)).reverse :=
  let text := Stream.fromFn seed.letterAt
  let grown := Seed.lengthGrows seed before
  let sourceLength: (text.slice before (2 * before + 1)).length = Succ before :=
    rewrite Stream.lengthSlice text before (2 * before + 1) then arithmetic []
  let addedLength: (text.slice (seed.lengthAfter before) (seed.lengthAfter (Succ before))).length = Succ before :=
    rewrite Stream.lengthSlice text (seed.lengthAfter before) (seed.lengthAfter (Succ before)) then arithmetic [grown]
  List.extGet _ _ (within =>
    if inside: within < Succ before then
      let index: before + (Succ before - 1 - within) = 2 * before - within := arithmetic [inside]
      rewrite Stream.getSlice text
            (seed.lengthAfter before)
            (seed.lengthAfter (Succ before))
            within
            (arithmetic [grown, inside]),
          List.getReverse (text.slice before (2 * before + 1)) within (arithmetic [sourceLength, inside]),
          sourceLength,
          Stream.getSlice text before (2 * before + 1) (Succ before - 1 - within) (arithmetic [inside]),
          Stream.fromFnAt seed.letterAt (seed.lengthAfter before + within),
          Stream.fromFnAt seed.letterAt (before + (Succ before - 1 - within)),
          index,
          Seed.letterAtCopied seed before within (arithmetic [inside])
    else
      let reversedLength: (text.slice before (2 * before + 1)).reverse.length = Succ before :=
        rewrite List.lengthReverse (text.slice before (2 * before + 1)) then sourceLength
      rewrite List.getPast
            (text.slice (seed.lengthAfter before) (seed.lengthAfter (Succ before)))
            within
            (arithmetic [addedLength, inside]),
          List.getPast (text.slice before (2 * before + 1)).reverse within (arithmetic [reversedLength, inside]))

--| The fast lookup's letters form the text the spec describes.
theorem Seed.letterAtExtends ∀ (seed: Seed): Extends seed (Stream.fromFn seed.letterAt) := {
  starts = List.extGet _ _ (position =>
    if inside: position < seed.letters.length then
      rewrite Stream.takeGet (Stream.fromFn seed.letterAt) seed.letters.length position inside,
          Stream.fromFnAt seed.letterAt position then
        Seed.letterAtInside seed position inside
    else
      let taken: ((Stream.fromFn seed.letterAt).take seed.letters.length).length = seed.letters.length :=
        Stream.takeLength (Stream.fromFn seed.letterAt) seed.letters.length
      rewrite List.getPast
            ((Stream.fromFn seed.letterAt).take seed.letters.length)
            position
            (arithmetic [taken, inside]),
          List.getPast seed.letters position (arithmetic [inside])),
  copies = step started => match step with | Succ before => Seed.letterAtCopies seed before
}

--| The password is the letters from `first` on of the text the spec describes.
theorem Parameters.farPasswordCorrect ∀ (parameters: Parameters) (text: Stream Char)
    (extends: Extends parameters.seed text):
    parameters.farPassword = Text.fromList (text.slice parameters.first (parameters.first + parameters.length)) :=
  let fast := Stream.fromFn parameters.seed.letterAt
  let same := Seed.extendsUnique parameters.seed text fast extends (Seed.letterAtExtends parameters.seed)
  let ending := parameters.first + parameters.length
  rewrite same then
    Eq.cong Text.fromList
      (List.extGet _ _ (index =>
        rewrite List.getMapRangeFrom parameters.seed.letterAt (ending - parameters.first) parameters.first index then
          match inside: index < ending - parameters.first with
            | True => (Stream.getSlice fast parameters.first ending index inside).flipped
            | False =>
              let past: (fast.slice parameters.first ending).length ≤ index :=
                rewrite Stream.lengthSlice fast parameters.first ending then arithmetic [inside]
              (List.getPast (fast.slice parameters.first ending) index past).flipped))

--| Part 2's password starts `shift` letters further on.
theorem Parameters.shiftedCorrect ∀ (parameters: Parameters) (shift: Nat) (text: Stream Char)
    (extends: Extends parameters.seed text):
    { parameters | first = parameters.first + shift }.farPassword
      = Text.fromList (text.slice (parameters.first + shift) (parameters.first + shift + parameters.length)) :=
  Parameters.farPasswordCorrect { parameters | first = parameters.first + shift } text extends

theorem solvePart2Correct ∀ (parameters: Parameters) (text: Stream Char)
    (extends: Extends parameters.seed text):
    solvePart2 parameters
      = Text.fromList
        (text.slice (parameters.first + 100000000000000) (parameters.first + 100000000000000 + parameters.length)) :=
  Parameters.shiftedCorrect parameters 100000000000000 text extends
