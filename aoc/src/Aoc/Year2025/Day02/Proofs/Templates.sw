--| Day 2, which templates `allTemplatesForRange` lists: exactly those that fit in
--| the digits of the range's end (`templateFits` and `fittingTemplateListed`);
--| every id of the range that is a block written two or more times has its
--| template listed (`writtenIdTemplateListed`), so the sum over the templates
--| misses no id; and no template is listed twice (`templatesDistinct`).
--
-- Kept apart from the program, so `stitchwort run Aoc.Year2025.Day02.main` doesn't
-- check it.

namespace Aoc.Year2025.Day02.Proofs
import Aoc.Common (..)
import Aoc.Common.Proofs (..)
import Aoc.Year2025.Day02 (..)
import Aoc.Year2025.Day02.Spec (..)
import Std (Add, And, Bool, Decidable, DecEq, Eq, Exists, List, Nat, Or, Void)

--| A template fits a range when it is a block of one or more digits written
--| two or more times, with no more digits than the range's end has.
def Fits (range: Range) (template: RepetitionTemplate): Prop :=
  (1 ≤ template.blockLength) ∧ ((2 ≤ template.copies) ∧ (template.blockLength * template.copies ≤ range.to.digitCount))

--| The same for sums: summing over the templates is summing over every block
--| length up to the digits and every number of copies from 2, the templates that
--| don't fit counting nothing. (Part2.sw sums the weighted terms this way.)
theorem betweenOne ∀ (n: Nat): List.range 1 (n + 1) = List.rangeFrom n 1 := rewrite (arithmetic: n + 1 - 1 = n)

theorem betweenTwo ∀ (n: Nat): List.range 2 (n + 1) = List.rangeFrom (n - 1) 2 := match n with
  | Zero => byComputing
  | Succ n => rewrite (arithmetic: n + 1 - 1 = n)

--| One block length's templates sum to the cell of each number of copies that fits: the
--| `filterMap` is a `filter` then a `map` (`List.filterMapIf`).
theorem blockLengthSum ∀ [auto add: Add c] (f: RepetitionTemplate → c) (size k: Nat):
    List.sumBy
      (List.filterMap (List.range 2 (size + 1)) (n =>
        if Nat.leq (k * n) size then Some ({ blockLength = k, copies = n }: RepetitionTemplate) else None))
      f
      = List.sumBy (List.range 2 (size + 1)) (n =>
        if Nat.leq (k * n) size then f { blockLength = k, copies = n } else Add.zero) :=
  rewrite List.filterMapIf (List.range 2 (size + 1)) (n => Nat.leq (k * n) size) (n =>
        ({ blockLength = k, copies = n }: RepetitionTemplate)),
      List.sumByMap _ _ _,
      List.sumByFilter _ _ _

theorem templatesSum ∀ [auto add: Add c] (r: Range) (f: RepetitionTemplate → c):
    List.sumBy (allTemplatesForRange r) f
      = List.sumBy (List.rangeFrom r.to.digitCount 1) (k =>
        List.sumBy (List.rangeFrom (r.to.digitCount - 1) 2) (n =>
          if Nat.leq (k * n) r.to.digitCount then f { blockLength = k, copies = n } else Add.zero)) :=
  let size := r.to.digitCount
  calc List.sumBy (allTemplatesForRange r) f
    _ = List.sumBy (List.range 1 (size + 1)) (k =>
        List.sumBy (List.range 2 (size + 1)) (n =>
          if Nat.leq (k * n) size then f { blockLength = k, copies = n } else Add.zero)) :=
      rewrite List.sumByFlatMap (List.range 1 (size + 1)) f _, blockLengthSum f size _
    _ = List.sumBy (List.rangeFrom size 1) (k =>
        List.sumBy (List.rangeFrom (size - 1) 2) (n =>
          if Nat.leq (k * n) size then f { blockLength = k, copies = n } else Add.zero)) :=
      rewrite betweenOne size, betweenTwo size

--| A template is its block length and its number of copies.
theorem templateEta ∀ (template: RepetitionTemplate):
    ({ blockLength = template.blockLength, copies = template.copies }: RepetitionTemplate) = template :=
  match template with | { blockLength, copies } => byComputing

--| A block length's own templates: those of the numbers of copies that fit.
theorem memBlockLength ∀ (size blockLength: Nat) (template: RepetitionTemplate):
    (List.Mem template
      (List.filterMap (List.range 2 (size + 1)) (copies =>
        if Nat.leq (blockLength * copies) size then Some ({ blockLength, copies }: RepetitionTemplate) else None)))
      ↔ (∃ (copies: Nat) => (copies ∈ List.range 2 (size + 1))
        ∧ (Nat.leq (blockLength * copies) size = True)
        ∧ (template = { blockLength, copies })) :=
  List.memFilterMapIf
    (List.range 2 (size + 1))
    (copies => Nat.leq (blockLength * copies) size)
    (copies => ({ blockLength, copies }: RepetitionTemplate))
    template

--| Membership: a template is listed exactly when it fits.
theorem listedIffFits ∀ (range: Range) (template: RepetitionTemplate):
    List.Mem template (allTemplatesForRange range) ↔ Fits range template :=
  let size := range.to.digitCount
  let inner: Nat → List RepetitionTemplate := blockLength =>
    List.filterMap (List.range 2 (size + 1)) (copies =>
      if Nat.leq (blockLength * copies) size then Some ({ blockLength, copies }: RepetitionTemplate) else None)
  {
    forward = listed =>
      Exists.elim ((List.memFlatMap inner template (List.range 1 (size + 1))).forward listed) (blockLength chosen =>
        Exists.elim ((memBlockLength size blockLength template).forward chosen.right) (copyCount kept =>
          rewrite kept.right.right then
            match (List.memRange blockLength 1 (size + 1)).forward
                chosen.left, (List.memRange copyCount 2 (size + 1)).forward kept.left with
              | Both oneLe _, Both twoLe _ => Both oneLe (Both twoLe kept.right.left))),
    backward = match
      | Both blockNotEmpty (Both writtenTwice room) =>
        (List.memFlatMap inner template (List.range 1 (size + 1))).backward
          (Witness template.blockLength
            (Both
              ((List.memRange template.blockLength 1 (size + 1)).backward
                (Both blockNotEmpty
                  (Nat.leLessSucc template.blockLength size
                    (arithmetic [Nat.leMulPos template.blockLength template.copies arithmetic]))))
              ((memBlockLength size template.blockLength template).backward
                (Witness template.copies
                  (Both
                    ((List.memRange template.copies 2 (size + 1)).backward
                      (Both writtenTwice
                        (Nat.leLessSucc template.copies size
                          (arithmetic [Nat.leMulPos template.copies template.blockLength blockNotEmpty]))))
                    (Both room (templateEta template).flipped))))))
  }

--| Membership (1): a listed template fits.
theorem templateFits ∀ (range: Range) (template: RepetitionTemplate)
    (listed: List.Mem template (allTemplatesForRange range)):
    Fits range template :=
  (listedIffFits range template).forward listed

--| Membership (2): a template that fits is listed.
theorem fittingTemplateListed ∀ (range: Range) (template: RepetitionTemplate)
    (fits: Fits range template):
    List.Mem template (allTemplatesForRange range) :=
  (listedIffFits range template).backward fits

--| Coverage: every invalid id in the range has its template listed. If `x` is
--| in the range and its digits are a block of `blockLength` digits written
--| `copies` (two or more) times, the template of that block length and that
--| many copies is in `allTemplatesForRange`.
theorem writtenIdTemplateListed ∀ (range: Range) (x: Nat)
    (inRange: List.Mem x range.ids) (blockLength copies: Nat)
    (written: writtenAs x.digits.toList blockLength copies = True)
    (atLeastTwo: 2 ≤ copies):
    List.Mem ({ blockLength, copies }: RepetitionTemplate) (allTemplatesForRange range) :=
  -- An x in the range is at most the range's end,
  let notAfterEnd: x ≤ range.to := match List.memRangeFrom x range.size range.from inRange with
    | Both afterStart beforeEnd => arithmetic
  -- so it has no more digits than the end does.
  let fewerDigits: x.digitCount ≤ range.to.digitCount := Nat.digitsLengthMono x range.to notAfterEnd
  -- The blocks fill the digits,
  let filled: blockLength * copies = x.digitCount := algebra [repCount x blockLength copies atLeastTwo written]
  -- so the block has a digit (or the x would have none)
  let blockNotEmpty: 1 ≤ blockLength := match blockLength with
    | Zero => arithmetic [Nat.digitsNonEmpty x]
    | Succ k => byComputing
  fittingTemplateListed range { blockLength, copies } (Both blockNotEmpty (Both atLeastTwo arithmetic))

--| No duplicates: the list holds each template once. Templates from
--| different block lengths differ in `blockLength`, and within one block
--| length, in `copies`.
theorem templatesDistinct ∀ (range: Range): List.Distinct (allTemplatesForRange range) :=
  let size := range.to.digitCount
  List.distinctFlatMap
    (blockLength =>
      List.filterMap (List.range 2 (size + 1)) (copies =>
        if Nat.leq (blockLength * copies) size then Some ({ blockLength, copies }: RepetitionTemplate) else None))
    (template => template.blockLength)
    (List.range 1 (size + 1))
    (List.distinctRange 1 (size + 1))
    (blockLength _ =>
      rewrite List.filterMapIf (List.range 2 (size + 1)) (copies => Nat.leq (blockLength * copies) size) (copies =>
            ({ blockLength, copies }: RepetitionTemplate)) then
        List.distinctMap
          (List.filter (List.range 2 (size + 1)) (copies => Nat.leq (blockLength * copies) size))
          (List.distinctFilter
            (List.range 2 (size + 1))
            (copies => Nat.leq (blockLength * copies) size)
            (List.distinctRange 2 (size + 1)))
          (copies => ({ blockLength, copies }: RepetitionTemplate))
          (x y same => Eq.cong (template => template.copies) same))
    (blockLength _ template listed =>
      Exists.elim ((memBlockLength size blockLength template).forward listed) (copyCount kept =>
        rewrite kept.right.right))
