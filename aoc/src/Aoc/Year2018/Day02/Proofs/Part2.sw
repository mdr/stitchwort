--| Part 2 is correct: `solvePart2` gives the common letters of two close IDs
--| in the list (`part2Sound`), and gives nothing only when no two IDs are
--| close (`part2Complete`).

namespace Aoc.Year2018.Day02.Proofs
import Aoc.Year2018.Day02 (..)
import Aoc.Year2018.Day02.Spec (..)
import Std (Eq, List, Map, NonEmptyList, Option, Text)

theorem boxIdOfLetters ∀ (a b: BoxId) (same: a.letters.toList = b.letters.toList): a = b := match a, b with
  | { letters = s }, { letters = t } =>
    let letters: s = t := calc s
      _ = Text.fromList s.toList := (Text.fromToList s).flipped
      _ = Text.fromList t.toList := rewrite same
      _ = t := Text.fromToList t
    rewrite letters

--| An ID's templates are those with the blank at one of its positions.
theorem memTemplates ∀ (boxId: BoxId) (template: Template)
    (member: template ∈ boxId.templates):
    ∃ (position: Nat) => position < boxId.letters.length ∧ template = boxId.templateWithBlankAt position :=
  let (position, inRange, made) :=
    List.memMapElim boxId.templateWithBlankAt template (List.range 0 boxId.letters.length) member
  (position, (List.memRangeBounds position 0 boxId.letters.length inRange).right, made.flipped)

theorem templateMem ∀ (boxId: BoxId) (position: Nat)
    (below: position < boxId.letters.length):
    boxId.templateWithBlankAt position ∈ boxId.templates :=
  List.memMap
    (List.range 0 boxId.letters.length)
    position
    (List.memRangeOf position 0 boxId.letters.length (arithmetic, below))
    boxId.templateWithBlankAt

--| An ID has no template twice: each has its blank somewhere else.
theorem templatesDistinct ∀ (boxId: BoxId): List.Distinct boxId.templates :=
  List.distinctMapOn boxId.templateWithBlankAt
    (List.range 0 boxId.letters.length)
    (List.distinctRange 0 boxId.letters.length)
    (i j inRange _ same =>
      List.setNoneMapSomeSamePosition boxId.letters.toList boxId.letters.toList i j
        (List.memRangeBounds i 0 boxId.letters.length inRange).right
        (Eq.cong .slots same))

--| A template two different IDs share shows they are close, and its letters
--| are theirs in common: the blank is at the same position in both
--| (`List.setNoneMapSomeSamePosition`), and `List.setNoneMapSomeSame` compares the rest.
theorem sharedTemplate ∀ (a b: BoxId) (template: Template)
    (apart: a ≠ b)
    (ofA: template ∈ a.templates)
    (ofB: template ∈ b.templates):
    Close a b ∧ template.commonLetters = commonLetters a b :=
  let (i, belowA, isA) := memTemplates a template ofA
  let (j, _, isB) := memTemplates b template ofB
  let slots: (a.letters.toList.map Some).set i None = (b.letters.toList.map Some).set j None :=
    Eq.cong .slots (isA.flipped.trans isB)
  let lengths: a.letters.length = b.letters.length := calc a.letters.length
    _ = ((a.letters.toList.map Some).set i None).length :=
      rewrite List.lengthSet (a.letters.toList.map Some) i None, List.lengthMap a.letters.toList Some
    _ = ((b.letters.toList.map Some).set j None).length := rewrite slots
    _ = b.letters.length :=
      rewrite List.lengthSet (b.letters.toList.map Some) j None, List.lengthMap b.letters.toList Some
  let samePosition: i = j := List.setNoneMapSomeSamePosition a.letters.toList b.letters.toList i j belowA slots
  match List.setNoneMapSomeSame a.letters.toList b.letters.toList i belowA
    (rewrite <- samePosition at slots then slots) with
    | Inl same => (apart (boxIdOfLetters a b same)).impossible
    | Inr (one, common) => ((lengths, one), rewrite isA then Eq.cong Text.fromList common.flipped)

--| Two close IDs are different, and share a template.
theorem closeShares ∀ (a b: BoxId)
    (close: Close a b):
    a ≠ b ∧ ∃ (template: Template) => template ∈ a.templates ∧ template ∈ b.templates :=
  let (lengths, one) := close
  let apart: a ≠ b := same =>
    let self: a.hammingDistance a = 0 := List.zipCountNeSelf a.letters.toList
    let selfOne: a.hammingDistance a = 1 := rewrite same then (rewrite same at one then one)
    (arithmetic: Void)
  let (i, below, blanked) := List.setNoneMapSomeOfOneApart a.letters.toList b.letters.toList lengths one
  let shared: a.templateWithBlankAt i = b.templateWithBlankAt i := Eq.cong (slots => ({ slots }: Template)) blanked
  (apart, a.templateWithBlankAt i, templateMem a i below, rewrite shared then templateMem b i (arithmetic))

--| Part 2 is sound: an answer is the common letters of two close IDs in the list.
--| The template found has a group of more than one ID, and the group has no
--| ID twice (`unique`, and no ID has a template twice), so two different
--| IDs share the template (`sharedTemplate`).
theorem part2Sound ∀ (boxIds: List BoxId) (letters: Text)
    (found: solvePart2 boxIds = Some letters):
    ∃ (a: BoxId) (b: BoxId) => a ∈ boxIds ∧ b ∈ boxIds ∧ Close a b ∧ letters = commonLetters a b :=
  let groups := groupByMulti boxIds.unique .templates
  match c: groups.findKey (_ ids => ids.length > 1) with
    | Some template =>
      let isLetters: template.commonLetters = letters := Option.someInjective found
      let (group, filed, long) := Map.findKeySome groups (_ ids => ids.length > 1) template c
      let distinct :=
        distinctGroupByMulti boxIds.unique BoxId.templates template group
          (List.distinctUnique boxIds)
          (boxId _ => templatesDistinct boxId)
          filed
      let (a, b, inGroupA, inGroupB, apart) := List.apartOfDistinct group.toList distinct (arithmetic)
      let (inA, ofA) := (memGroupByMulti boxIds.unique BoxId.templates template group filed a).forward inGroupA
      let (inB, ofB) := (memGroupByMulti boxIds.unique BoxId.templates template group filed b).forward inGroupB
      let (close, common) := sharedTemplate a b template apart ofA ofB
      (
        a,
        b,
        (List.memUnique a boxIds).forward inA,
        (List.memUnique b boxIds).forward inB,
        close,
        isLetters.flipped.trans common
      )

--| Part 2 is complete: no answer means no two IDs in the list are close.
--| Two close IDs share a template (`closeShares`), so its group holds both
--| and is longer than one, which `findKey` would have found.
theorem part2Complete ∀ (boxIds: List BoxId)
    (none: solvePart2 boxIds = None) (a b: BoxId)
    (hasA: a ∈ boxIds)
    (hasB: b ∈ boxIds):
    ¬Close a b :=
  let groups := groupByMulti boxIds.unique .templates
  match c: groups.findKey (_ ids => ids.length > 1) with
    | None =>
      let noneLong := (Map.findKeyNone groups (_ ids => ids.length > 1)).forward c
      close =>
        let (apart, template, ofA, ofB) := closeShares a b close
        let (group, filed, inGroupA) :=
          groupByMultiHas boxIds.unique BoxId.templates template a ((List.memUnique a boxIds).backward hasA) ofA
        let inGroupB := (memGroupByMulti boxIds.unique BoxId.templates template group filed b).backward (
          (List.memUnique b boxIds).backward hasB,
          ofB
        )
        let long := List.longOfApart group.toList a b inGroupA inGroupB apart
        let short := Map.anyFalseGet groups (_ ids => ids.length > 1) noneLong template group filed
        (arithmetic: Void)
