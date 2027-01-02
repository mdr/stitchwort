-- The dates come in rising order. General lemmas about lists first.
namespace Agenda.Spec
import Agenda (..)
import Std (Bool, Date, Eq, Int, List, Nat, Option, Void, byDecision)
import Std.Date.Weekday (..)

theorem pairwiseFilter ∀ (rel: a → a → Prop) (keep: a → Bool) (xs: List a)
    (rises: List.Pairwise rel xs):
    List.Pairwise rel (xs.filter keep) :=
  match xs with
    | [] => ()
    | [x, ..rest] =>
      let (first, others) := rises
      let more := pairwiseFilter rel keep rest others
      match keep x with
        | True =>
          Both (List.allOfMem _ _ (y member => List.memOfAll _ rest first y (List.memFilter.forward member).left)) more
        | False => more

theorem pairwiseAppend ∀ (rel: a → a → Prop) (xs ys: List a)
    (front: List.Pairwise rel xs)
    (back: List.Pairwise rel ys) (across: ∀ (x ∈ xs) (y ∈ ys) => rel x y):
    List.Pairwise rel (xs ++ ys) :=
  match xs with
    | [] => back
    | [x, ..rest] =>
      Both
        (List.allAppend _ rest ys front.left (List.allOfMem _ ys (y member => across x (Inl byComputing) y member)))
        (pairwiseAppend rel rest ys front.right back (z inRest y member => across z (Inr inRest) y member))

--| A list of lists joined is in order when each is, and everything in an
--| earlier one is before everything in a later one.
theorem pairwiseFlatMap ∀ (rel: b → b → Prop) (f: a → List b) (before: a → a → Prop) (xs: List a)
    (outer: List.Pairwise before xs)
    (inner: ∀ (x: a) => List.Pairwise rel (f x))
    (across: ∀ (x y: a) => before x y → (∀ (u ∈ f x) (v ∈ f y) => rel u v)):
    List.Pairwise rel (xs.flatMap f) :=
  match xs with
    | [] => ()
    | [x, ..rest] =>
      pairwiseAppend rel
        (f x)
        (rest.flatMap f)
        (inner x)
        (pairwiseFlatMap rel f before rest outer.right inner across)
        (u inFirst v member =>
          let (y, later, inLater) := List.memFlatMap.forward member
          across x y (List.memOfAll _ rest outer.left y later) u inFirst v inLater)

theorem pairwiseFilterMap ∀ (rel: b → b → Prop) (f: a → Option b) (before: a → a → Prop) (xs: List a)
    (outer: List.Pairwise before xs)
    (across: ∀ (x y: a) => before x y → ∀ (u v: b) => f x = Some u → f y = Some v → rel u v):
    List.Pairwise rel (xs.filterMap f) :=
  match xs with
    | [] => ()
    | [x, ..rest] =>
      let more := pairwiseFilterMap rel f before rest outer.right across
      match here: f x with
        | None => more
        | Some u =>
          let later := List.allOfMem (v => rel u v) _ (v member =>
            let (y, inRest, made) := (List.memFilterMap f v rest).forward member
            across x y (List.memOfAll _ rest outer.left y inRest) u v here made)
          Both later more

theorem sortedOfSteps ∀ (le: a → a → Bool)
    (xs: List a) (steps: ∀ (i: Nat) (x y: a) => xs.get i = Some x → xs.get (i + 1) = Some y → le x y):
    List.Sorted le xs :=
  match xs with
    | [] => ()
    | [x] => ((), ())
    | [x, y, ..rest] =>
      Both
        (steps 0 x y byComputing byComputing)
        (sortedOfSteps le [y, ..rest] (i u v first second => steps (i + 1) u v first second))

theorem stepRangeRises ∀ (from until step: Nat): List.Pairwise (a b => a < b) (List.stepRange from until step) :=
  if none: step = 0 then
    rewrite none then
      if some: from < until then rewrite List.stepRangeZero from until some then ((), ())
      rewrite List.stepRangeZeroEmpty from until arithmetic then ()
  let lt: Nat → Nat → Bool := a b => a < b
  List.pairwiseOfSorted lt
    (x y z xy yz => arithmetic [xy, yz]) _
    (sortedOfSteps lt (List.stepRange from until step) (i x y first second =>
      let xAt := List.getStepRange from until step i (List.getSomeLt _ i x first)
      let yAt := List.getStepRange from until step (i + 1) (List.getSomeLt _ (i + 1) y second)
      let xIs: from + i * step = x := Option.someInjective (Eq.trans xAt.flipped first)
      let yIs: from + (i + 1) * step = y := Option.someInjective (Eq.trans yAt.flipped second)
      let next: (i + 1) * step = i * step + step := algebra
      arithmetic))
