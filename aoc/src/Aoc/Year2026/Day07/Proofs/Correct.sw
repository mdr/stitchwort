namespace Aoc.Year2026.Day07.Proofs
import Aoc.Year2026.Day07 (..)
import Aoc.Common (Constraint, Inference, LinearEquation, ConstraintProblem, Store, Values)
import Aoc.Common.Proofs (..)
import Aoc.Common.Proofs.LinearEquation (fromTermsHolds, fromTermsTotal)
import Std (Add, Bool, DecEq, Eq, Fail, List, Map, Nat, Option, Rat, Result, Set, Text, VectorSpace, Void)

type Placement = LocationName → Place

def Placement.Satisfies (placement: Placement) (instruction: Instruction): Prop := match instruction.description with
  | At place => placement instruction.location = place
  | OffsetFrom offset origin => placement instruction.location = placement origin + offset
  | Between first second =>
    placement instruction.location = VectorSpace.scale (1 / 2) (placement first + placement second)

def Placement.on (placement: Placement) (names: Set LocationName): Map LocationName Place :=
  Map.fromKeys names placement

theorem Placement.onGet ∀ (placement: Placement) (names: Set LocationName) (name: LocationName)
    (named: name ∈ names):
    (placement.on names).get name = Some (placement name) :=
  rewrite Map.getFromKeys names placement name, named

theorem Placement.onValue ∀ (placement: Placement) (names: Set LocationName) (name: LocationName)
    (named: name ∈ names):
    valueOr (placement.on names) name = placement name :=
  rewrite Placement.onGet placement names name named

theorem Placement.holdsIff ∀ (placement: Placement) (names: Set LocationName)
    (terms: List (LocationName, Rat)) (constant: Place)
    (covers: (LinearEquation.fromTerms terms constant).terms.keys ⊆ names):
    (LinearEquation.fromTerms terms constant).holds (placement.on names)
      ↔ termsTotal (placement.on (names ∪ (terms.map (.fst)).toSet)) Add.zero terms = constant :=
  let equation := LinearEquation.fromTerms terms constant
  let a := placement.on names
  let full := placement.on (names ∪ (terms.map (.fst)).toSet)
  let named: ∀ (x: LocationName) (c: Rat) => (x, c) ∈ equation.terms.toList → x ∈ names := x c member =>
    covers x
      (Map.memKeysOfContains equation.terms x (Map.containsOfMemToList equation.terms x (x, c) member byComputing))
  let coversA: Covers a equation.terms.toList := x c member =>
    (placement x, Placement.onGet placement names x (named x c member))
  let agree: ∀ (x: LocationName) (c: Rat) => (x, c) ∈ equation.terms.toList → valueOr a x = valueOr full x :=
    x c member =>
      let inNames := named x c member
      Eq.trans
        (Placement.onValue placement names x inNames)
        (Placement.onValue placement
          (names ∪ (terms.map (.fst)).toSet)
          x
          ((Set.memUnion _ _ x).backward (Inl inNames))).flipped
  let same: termsTotal a Add.zero terms = termsTotal full Add.zero terms := calc termsTotal a Add.zero terms
    _ = total a equation.terms := (fromTermsTotal a terms constant).flipped
    _ = total full equation.terms := termsTotalAgree a full Add.zero equation.terms.toList agree
    _ = termsTotal full Add.zero terms := fromTermsTotal full terms constant
  let base := fromTermsHolds terms constant a coversA
  {
    forward = holds => Eq.trans same.flipped (base.forward holds),
    backward = total => base.backward (Eq.trans same total)
  }

theorem Placement.fullValue ∀ (placement: Placement) (names: Set LocationName)
    (terms: List (LocationName, Rat)) (name: LocationName)
    (listed: name ∈ terms.map (.fst)):
    valueOr (placement.on (names ∪ (terms.map (.fst)).toSet)) name = placement name :=
  Placement.onValue placement _ name
    ((Set.memUnion _ _ name).backward (Inr ((Set.containsFromListIff _ name).backward listed)))

theorem Instruction.equationHolds ∀ (instruction: Instruction) (placement: Placement) (names: Set LocationName)
    (covers: instruction.equation.terms.keys ⊆ names):
    instruction.equation.holds (placement.on names) ↔ placement.Satisfies instruction :=
  match instruction with
    | { location, description } =>
      match description with
        | At place =>
          let terms: List (LocationName, Rat) := [(location, 1)]
          let full := placement.on (names ∪ (terms.map (.fst)).toSet)
          let viaTotal := Placement.holdsIff placement names terms place covers
          let here := placement location
          let summed: termsTotal full Add.zero terms = here := calc termsTotal full Add.zero terms
            _ = Add.zero + VectorSpace.scale (1: Rat) (valueOr full location) := byComputing
            _ = Add.zero + VectorSpace.scale (1: Rat) here :=
              rewrite Placement.fullValue placement names terms location (Inl byComputing)
            _ = here := rewrite VectorSpace.scaleOne here, Add.zeroAdd here
          {
            forward = holds => Eq.trans summed.flipped (viaTotal.forward holds),
            backward = there => viaTotal.backward (Eq.trans summed there)
          }
        | OffsetFrom offset origin =>
          let terms: List (LocationName, Rat) := [(location, 1), (origin, -1)]
          let full := placement.on (names ∪ (terms.map (.fst)).toSet)
          let viaTotal := Placement.holdsIff placement names terms offset covers
          let here := placement location
          let from := placement origin
          let sum := Add.zero + VectorSpace.scale (1: Rat) here + VectorSpace.scale (-1: Rat) from
          let summed: termsTotal full Add.zero terms = sum := calc termsTotal full Add.zero terms
            _ = Add.zero
                + VectorSpace.scale (1: Rat) (valueOr full location)
                + VectorSpace.scale (-1: Rat) (valueOr full origin) := byComputing
            _ = Add.zero + VectorSpace.scale (1: Rat) here + VectorSpace.scale (-1: Rat) (valueOr full origin) :=
              Eq.cong
                (t => Add.zero + VectorSpace.scale (1: Rat) t + VectorSpace.scale (-1: Rat) (valueOr full origin))
                (Placement.fullValue placement names terms location (Inl byComputing))
            _ = sum :=
              Eq.cong
                (t => Add.zero + VectorSpace.scale (1: Rat) here + VectorSpace.scale (-1: Rat) t)
                (Placement.fullValue placement names terms origin (Inr (Inl byComputing)))
          {
            forward = holds =>
              let same := Eq.trans summed.flipped (viaTotal.forward holds)
              let sameX: 0 + 1 * here.x + -1 * from.x = offset.x := Eq.cong (.x) same
              let sameY: 0 + 1 * here.y + -1 * from.y = offset.y := Eq.cong (.y) same
              let x: here.x = from.x + offset.x := algebra [sameX]
              let y: here.y = from.y + offset.y := algebra [sameY]
              Place.ext here (from + offset) x y,
            backward = there =>
              let thereX: here.x = from.x + offset.x := Eq.cong (.x) there
              let thereY: here.y = from.y + offset.y := Eq.cong (.y) there
              let x: 0 + 1 * here.x + -1 * from.x = offset.x := algebra [thereX]
              let y: 0 + 1 * here.y + -1 * from.y = offset.y := algebra [thereY]
              viaTotal.backward (Eq.trans summed (Place.ext sum offset x y))
          }
        | Between first second =>
          let terms: List (LocationName, Rat) := [(location, 2), (first, -1), (second, -1)]
          let full := placement.on (names ∪ (terms.map (.fst)).toSet)
          let viaTotal := Placement.holdsIff placement names terms Add.zero covers
          let here := placement location
          let one := placement first
          let other := placement second
          let sum :=
            Add.zero
              + VectorSpace.scale (2: Rat) here
              + VectorSpace.scale (-1: Rat) one
              + VectorSpace.scale (-1: Rat) other
          let summed: termsTotal full Add.zero terms = sum := calc termsTotal full Add.zero terms
            _ = Add.zero
                + VectorSpace.scale (2: Rat) (valueOr full location)
                + VectorSpace.scale (-1: Rat) (valueOr full first)
                + VectorSpace.scale (-1: Rat) (valueOr full second) := byComputing
            _ = Add.zero
                + VectorSpace.scale (2: Rat) here
                + VectorSpace.scale (-1: Rat) (valueOr full first)
                + VectorSpace.scale (-1: Rat) (valueOr full second) :=
              Eq.cong
                (t =>
                  Add.zero
                    + VectorSpace.scale (2: Rat) t
                    + VectorSpace.scale (-1: Rat) (valueOr full first)
                    + VectorSpace.scale (-1: Rat) (valueOr full second))
                (Placement.fullValue placement names terms location (Inl byComputing))
            _ = Add.zero
                + VectorSpace.scale (2: Rat) here
                + VectorSpace.scale (-1: Rat) one
                + VectorSpace.scale (-1: Rat) (valueOr full second) :=
              Eq.cong
                (t =>
                  Add.zero
                    + VectorSpace.scale (2: Rat) here
                    + VectorSpace.scale (-1: Rat) t
                    + VectorSpace.scale (-1: Rat) (valueOr full second))
                (Placement.fullValue placement names terms first (Inr (Inl byComputing)))
            _ = sum :=
              Eq.cong
                (t =>
                  Add.zero
                    + VectorSpace.scale (2: Rat) here
                    + VectorSpace.scale (-1: Rat) one
                    + VectorSpace.scale (-1: Rat) t)
                (Placement.fullValue placement names terms second (Inr (Inr (Inl byComputing))))
          let half: (2: Rat) * (1 / 2) = 1 := byComputing
          let halfFlipped := half.flipped
          {
            forward = holds =>
              let same := Eq.trans summed.flipped (viaTotal.forward holds)
              let sameX: 0 + 2 * here.x + -1 * one.x + -1 * other.x = 0 := Eq.cong (.x) same
              let sameY: 0 + 2 * here.y + -1 * one.y + -1 * other.y = 0 := Eq.cong (.y) same
              let x: here.x = 1 / 2 * (one.x + other.x) := algebra [1 / 2 * sameX, here.x * halfFlipped]
              let y: here.y = 1 / 2 * (one.y + other.y) := algebra [1 / 2 * sameY, here.y * halfFlipped]
              Place.ext here (VectorSpace.scale (1 / 2) (one + other)) x y,
            backward = there =>
              let thereX: here.x = 1 / 2 * (one.x + other.x) := Eq.cong (.x) there
              let thereY: here.y = 1 / 2 * (one.y + other.y) := Eq.cong (.y) there
              let x: 0 + 2 * here.x + -1 * one.x + -1 * other.x = 0 := algebra [2 * thereX, (one.x + other.x) * half]
              let y: 0 + 2 * here.y + -1 * one.y + -1 * other.y = 0 := algebra [2 * thereY, (one.y + other.y) * half]
              viaTotal.backward (Eq.trans summed (Place.ext sum Add.zero x y))
          }

theorem Placement.onSome ∀ (placement: Placement) (names: Set LocationName) (name: LocationName) (place: Place)
    (got: (placement.on names).get name = Some place):
    placement name = place :=
  if named: name ∈ names then Option.someInjective (Eq.trans (Placement.onGet placement names name named).flipped got)
  else
    let none: (placement.on names).get name = None :=
      rewrite Map.getFromKeys names placement name, Bool.falseOfNotTrue _ named
    Void.impossible (Option.noneNotSome _ (Eq.trans none.flipped got))

--| Checking each numbered instruction fails at the first impossible one, with its message.
theorem validateEach ∀ (numbered: List (Nat, Instruction)):
    Fail.toResult (() =>
      numbered.forEach ((index, instruction) =>
        Fail.ensure (!instruction.impossible) "instruction ${index + 1} leaves ${instruction.location.value} nowhere"))
      = match numbered.find (.snd.impossible) with
        | Some (index, instruction) => Err "instruction ${index + 1} leaves ${instruction.location.value} nowhere"
        | None => Ok () :=
  match numbered with
    | [] => byComputing
    | [(index, instruction), ..rest] =>
      match i: instruction.impossible with
        | True => byComputing
        | False => rewrite <- validateEach rest

theorem validateResult ∀ (instructions: List Instruction):
    Fail.toResult (() => validateInstructions instructions)
      = match instructions.withIndex.find (.snd.impossible) with
        | Some (index, instruction) => Err "instruction ${index + 1} leaves ${instruction.location.value} nowhere"
        | None => Ok () :=
  validateEach instructions.withIndex

def locateAfter (instructions: List Instruction) (location: LocationName): {Fail} Place :=
  match (locationsProblem instructions).deduce with
    | Deduced known => known.get location |> .orFail "the instructions don't fix where ${location.value} is"
    | Conflict conflicted constraint =>
      if constraint < instructions.length then
        Fail.fail "instruction ${constraint + 1} leaves ${conflicted.value} nowhere"
      else Fail.fail "the instructions together leave ${conflicted.value} nowhere"

theorem locateThen ∀ (instructions: List Instruction) (location: LocationName):
    Fail.toResult (() => locate instructions location)
      = Result.flatMap (Fail.toResult (() => validateInstructions instructions)) (_ =>
        Fail.toResult (() => locateAfter instructions location)) :=
  Fail.toResultThen (() => validateInstructions instructions) (_ => locateAfter instructions location)

theorem locateDeduced ∀ (instructions: List Instruction) (location: LocationName) (known: Map LocationName Place)
    (clear: instructions.withIndex.find (.snd.impossible) = None)
    (deduced: (locationsProblem instructions).deduce = Deduced known):
    Fail.toResult (() => locate instructions location)
      = Option.toResult (known.get location) "the instructions don't fix where ${location.value} is" :=
  rewrite locateThen instructions location, validateResult instructions, clear, deduced then
    match g: known.get location with
      | None => byComputing
      | Some place => byComputing

theorem locationsLawful ∀ (instructions: List Instruction): (locationsProblem instructions).Lawful :=
  let equations := instructions.map (.equation)
  Constraint.lawfulOfProblem (locationsProblem instructions) (c member =>
    match List.memAppend c (equations.map Constraint.linear) [Constraint.linearSystem equations] member with
      | Inl single =>
        let (equation, inEquations, made) := List.memMapElim Constraint.linear c equations single
        rewrite <- made then Constraint.linearLawful equation
      | Inr (Inl same) => rewrite <- same then Constraint.linearSystemLawful equations
      | Inr (Inr none) => none.impossible)

theorem locationsSolution ∀ (instructions: List Instruction)
    (placement: Placement) (obeys: ∀ (instruction ∈ instructions) => placement.Satisfies instruction):
    (locationsProblem instructions).Solution (placement.on (locationsProblem instructions).variables) :=
  let problem := locationsProblem instructions
  let equations := instructions.map (.equation)
  let names := problem.variables
  let a := placement.on names
  let each: ∀ (name ∈ problem.variables) => ∃ (place: Place) => a.get name = Some place
    ∧ ∀ (all: Set Place) => problem.values name = Among all → place ∈ all :=
    name member => (placement name, Placement.onGet placement names name member, all among => cases)
  let outside: ∀ (name: LocationName) => name ∉ problem.variables → a.get name = None := name missing =>
    let notNamed: ¬(name ∈ names) := named => missing named
    rewrite Map.getFromKeys names placement name, Bool.falseOfNotTrue _ notNamed
  let holdsEach: ∀ (equation ∈ equations) => equation.holds a := equation member =>
    let (instruction, inInstructions, made) := List.memMapElim (.equation) equation instructions member
    let covers: instruction.equation.terms.keys ⊆ names := name inKeys =>
      (Set.containsFromListIff _ name).backward
        ((List.memFlatMap (.terms.keys) name equations).backward (
          instruction.equation,
          List.memMap instructions instruction inInstructions (.equation),
          inKeys
        ))
    rewrite <- made then
      (Instruction.equationHolds instruction placement names covers).backward (obeys instruction inInstructions)
  let holdsAll: ∀ (c ∈ problem.constraints) => c.holds a := c member =>
    match List.memAppend c (equations.map Constraint.linear) [Constraint.linearSystem equations] member with
      | Inl single =>
        let (equation, inEquations, made) := List.memMapElim Constraint.linear c equations single
        rewrite <- made, holdsEach equation inEquations
      | Inr (Inl same) => rewrite <- same then (List.allReads equations (.holds a)).backward holdsEach
      | Inr (Inr none) => none.impossible
  (each, outside, holdsAll)

def failureOf (result: Result Place Text): Text := match result with
  | Ok _ => ""
  | Err message => message

theorem locateFound ∀ (instructions: List Instruction) (location: LocationName) (index: Nat) (instruction: Instruction)
    (found: instructions.withIndex.find (.snd.impossible) = Some (index, instruction)):
    Fail.toResult (() => locate instructions location)
      = Err "instruction ${index + 1} leaves ${instruction.location.value} nowhere" :=
  rewrite locateThen instructions location, validateResult instructions, found

--| The errors other than "don't fix" don't start as it does.
theorem locateConflictFails ∀ (instructions: List Instruction) (location conflicted: LocationName) (constraint: Nat)
    (clear: instructions.withIndex.find (.snd.impossible) = None)
    (conflict: (locationsProblem instructions).deduce = Conflict conflicted constraint):
    ∃ (message: Text) => Fail.toResult (() => locate instructions location) = Err message
      ∧ message.startsWith "the instructions don't" = False :=
  rewrite locateThen instructions location, validateResult instructions, clear, conflict then
    match s: constraint < instructions.length with
      | True => ("instruction ${constraint + 1} leaves ${conflicted.value} nowhere", byComputing, byComputing)
      | False => ("the instructions together leave ${conflicted.value} nowhere", byComputing, byComputing)

theorem locateConflicted ∀ (instructions: List Instruction) (location conflicted: LocationName) (constraint: Nat)
    (clear: instructions.withIndex.find (.snd.impossible) = None)
    (conflict: (locationsProblem instructions).deduce = Conflict conflicted constraint) (answer: Place):
    Fail.toResult (() => locate instructions location) ≠ Ok answer :=
  same =>
    let (message, err, _) := locateConflictFails instructions location conflicted constraint clear conflict
    Result.errNotOk (Eq.trans err.flipped same)

theorem locateClear ∀ (instructions: List Instruction) (location: LocationName) (answer: Place)
    (answered: Fail.toResult (() => locate instructions location) = Ok answer):
    instructions.withIndex.find (.snd.impossible) = None :=
  let byFound: ∀ (f: Option (Nat, Instruction)) => instructions.withIndex.find (.snd.impossible) = f
    → instructions.withIndex.find (.snd.impossible) = None :=
    f found =>
      match f with
        | None => found
        | Some (index, instruction) =>
          Void.impossible
            (Result.errNotOk (Eq.trans (locateFound instructions location index instruction found).flipped answered))
  byFound _ byComputing

theorem notDontFix ∀ (location: LocationName) (message: Text)
    (same: message = "the instructions don't fix where ${location.value} is")
    (starts: message.startsWith "the instructions don't" = False):
    Void :=
  let dontFix: Text.startsWith "the instructions don't fix where ${location.value} is" "the instructions don't"
    = True :=
    byComputing
  Bool.trueNotFalse (Eq.trans dontFix.flipped (rewrite <- same then starts))

theorem locateForced ∀ (instructions: List Instruction) (location: LocationName) (answer: Place) (placement: Placement)
    (answered: Fail.toResult (() => locate instructions location) = Ok answer)
    (obeys: ∀ (instruction ∈ instructions) => placement.Satisfies instruction):
    placement location = answer :=
  let clear := locateClear instructions location answer answered
  let problem := locationsProblem instructions
  let names := problem.variables
  let byInference: ∀ (inference: Inference LocationName Place) => problem.deduce = inference
    → placement location = answer :=
    inference d =>
      match inference with
        | Deduced known =>
          let result := Eq.trans (locateDeduced instructions location known clear d).flipped answered
          match g: known.get location with
            | Some place =>
              let same: place = answer := Result.okInjective result
              let forced :=
                ConstraintProblem.deduceForced problem known
                  (placement.on names)
                  location
                  place
                  (locationsLawful instructions)
                  d
                  (locationsSolution instructions placement obeys)
                  g
              rewrite Placement.onSome placement names location place forced then same
        | Conflict conflicted constraint =>
          Void.impossible (locateConflicted instructions location conflicted constraint clear d answer answered)
  byInference problem.deduce byComputing

theorem solvePart1Forced ∀ (instructions: List Instruction) (answer: Place) (placement: Placement)
    (answered: Fail.toResult (() => solvePart1 instructions) = Ok answer)
    (obeys: ∀ (instruction ∈ instructions) => placement.Satisfies instruction):
    placement (LocationName "SHOVEL") = answer :=
  locateForced instructions (LocationName "SHOVEL") answer placement answered obeys

theorem solvePart2Forced ∀ (instructions: List Instruction) (answer: Place) (placement: Placement)
    (answered: Fail.toResult (() => solvePart2 instructions) = Ok answer)
    (obeys: ∀ (instruction ∈ instructions) => placement.Satisfies instruction):
    placement (LocationName "X") = answer :=
  locateForced instructions (LocationName "X") answer placement answered obeys

theorem locateConflict ∀ (instructions: List Instruction) (conflicted: LocationName) (constraint: Nat)
    (conflict: (locationsProblem instructions).deduce = Conflict conflicted constraint) (placement: Placement):
    ¬(∀ (instruction ∈ instructions) => placement.Satisfies instruction) :=
  obeys =>
    ConstraintProblem.deduceConflict
      (locationsProblem instructions)
      conflicted
      constraint
      (placement.on (locationsProblem instructions).variables)
      (locationsLawful instructions)
      conflict
      (locationsSolution instructions placement obeys)

--| An assignment that balances every instruction's equation places the locations so that every
--| instruction holds.
theorem balancedObeys ∀ (instructions: List Instruction) (a: Map LocationName Place)
    (balanced: ∀ (e ∈ instructions.map (.equation)) => Balanced a e):
    ∀ (instruction ∈ instructions) => Placement.Satisfies (name => valueOr a name) instruction :=
  let problem := locationsProblem instructions
  let equations := instructions.map (.equation)
  let names := problem.variables
  let placement: Placement := name => valueOr a name
  instruction inInstructions =>
    let equation := instruction.equation
    let covers: equation.terms.keys ⊆ names := name inKeys =>
      (Set.containsFromListIff _ name).backward
        ((List.memFlatMap (.terms.keys) name equations).backward (
          equation,
          List.memMap instructions instruction inInstructions (.equation),
          inKeys
        ))
    let inNames: ∀ (name: LocationName) (c: Rat) => (name, c) ∈ equation.terms.toList → name ∈ names := name c member =>
      covers name
        (Map.memKeysOfContains equation.terms name
          (Map.containsOfMemToList equation.terms name (name, c) member byComputing))
    let coversOn: Covers (placement.on names) equation.terms.toList := name c member =>
      (placement name, Placement.onGet placement names name (inNames name c member))
    let balancedHere: Balanced a equation :=
      balanced equation (List.memMap instructions instruction inInstructions (.equation))
    let totalOn: total (placement.on names) equation.terms = equation.constant :=
      calc total (placement.on names) equation.terms
        _ = total a equation.terms :=
          termsTotalAgree (placement.on names) a Add.zero equation.terms.toList (name c member =>
            Placement.onValue placement names name (inNames name c member))
        _ = equation.constant := balancedHere
    (Instruction.equationHolds instruction placement names covers).forward
      (holdsOfTotal equation (placement.on names) coversOn totalOn)

theorem locateConsistent ∀ (instructions: List Instruction) (location: LocationName) (answer: Place)
    (answered: Fail.toResult (() => locate instructions location) = Ok answer):
    ∃ (placement: Placement) => ∀ (instruction ∈ instructions) => placement.Satisfies instruction :=
  let clear := locateClear instructions location answer answered
  let problem := locationsProblem instructions
  let equations := instructions.map (.equation)
  let names := problem.variables
  let system := Constraint.linearSystem equations
  let byInference: ∀ (inference: Inference LocationName Place) => problem.deduce = inference
    → ∃ (placement: Placement) => ∀ (instruction ∈ instructions) => placement.Satisfies instruction :=
    inference d =>
      match inference with
        | Deduced known =>
          let result := Eq.trans (locateDeduced instructions location known clear d).flipped answered
          match g: known.get location with
            | Some place =>
              let named: location ∈ problem.variables :=
                ConstraintProblem.deducedVariables problem known d location place g
              let inSystem: system ∈ problem.constraints :=
                List.memAppendRight system (equations.map Constraint.linear) [system] (Inl byComputing)
              let (s, changed, next, narrowed, _, applied, sameHas, _) :=
                ConstraintProblem.deduceRan problem known d system inSystem _
                  (Inl byComputing)
                  location
                  ((List.memUnique location _).backward ((Set.containsFromListIff _ location).forward named))
              let declared: ∀ (name ∈ system.scope) => s.Has name := name member =>
                (sameHas name).backward
                  ((ConstraintProblem.storeHas problem name).backward
                    ((Set.containsFromListIff _ name).backward ((List.memUnique name _).forward member)))
              let (a, balanced) :=
                Constraint.linearSystemRan equations _
                  (Inl byComputing)
                  s
                  changed
                  next
                  narrowed
                  applied
                  declared
                  location
                  ((List.memUnique location _).backward ((Set.containsFromListIff _ location).forward named))
              (name => valueOr a name, balancedObeys instructions a balanced)
        | Conflict conflicted constraint =>
          Void.impossible (locateConflicted instructions location conflicted constraint clear d answer answered)
  byInference problem.deduce byComputing

theorem Instruction.equationNonzero ∀ (instruction: Instruction): NonzeroTerms instruction.equation :=
  match instruction with
    | { location, description } =>
      match description with
        | At place => fromTermsNonzero [(location, 1)] place
        | OffsetFrom offset origin => fromTermsNonzero [(location, 1), (origin, -1)] offset
        | Between first second => fromTermsNonzero [(location, 2), (first, -1), (second, -1)] Add.zero

theorem Instruction.impossibleUnsatisfied ∀ (instruction: Instruction)
    (impossible: instruction.impossible = True) (placement: Placement):
    ¬placement.Satisfies instruction :=
  satisfied =>
    let equation := instruction.equation
    let (empty, nonzero) := Bool.andElim _ _ impossible
    let none: equation.terms.size = 0 := Nat.equalSound _ _ empty
    let noKeys: equation.terms.keys = [] := List.lengthZero _ (Eq.trans (Map.lengthKeys equation.terms) none)
    let noTerms: equation.terms.toList = [] := List.lengthZero _ (Eq.trans (Map.sizeToList equation.terms).flipped none)
    let covers: equation.terms.keys ⊆ Set.empty := name inKeys => Void.impossible (rewrite noKeys at inKeys then inKeys)
    let holds := (Instruction.equationHolds instruction placement Set.empty covers).backward satisfied
    let (_, balanced) := totalOfHolds equation (placement.on Set.empty) holds
    let zeroTotal: termsTotal (placement.on Set.empty) Add.zero equation.terms.toList = Add.zero := rewrite noTerms
    DecEq.neTrue nonzero (Eq.trans balanced.flipped zeroTotal)

--| Every error but "don't fix" is honest: no placement obeys every instruction.
theorem locateContradiction ∀ (instructions: List Instruction) (location: LocationName) (message: Text)
    (answered: Fail.toResult (() => locate instructions location) = Err message)
    (other: message ≠ "the instructions don't fix where ${location.value} is") (placement: Placement):
    ¬(∀ (instruction ∈ instructions) => placement.Satisfies instruction) :=
  obeys =>
    let byFound: ∀ (f: Option (Nat, Instruction)) => instructions.withIndex.find (.snd.impossible) = f → Void :=
      f found =>
        match f with
          | Some (index, instruction) =>
            let (impossible, listed) :=
              List.findSome instructions.withIndex (.snd.impossible) (index, instruction) found
            let inInstructions: instruction ∈ instructions :=
              List.memOfGet instructions index instruction
                ((List.memWithIndex instructions index instruction).forward listed)
            Instruction.impossibleUnsatisfied instruction impossible placement (obeys instruction inInstructions)
          | None =>
            let byInference: ∀ (inference: Inference LocationName Place) => (locationsProblem instructions).deduce
              = inference
              → Void :=
              inference d =>
                match inference with
                  | Conflict conflicted constraint =>
                    locateConflict instructions conflicted constraint d placement obeys
                  | Deduced known =>
                    let result := Eq.trans (locateDeduced instructions location known found d).flipped answered
                    match g: known.get location with
                      | None => other (Eq.cong failureOf result).flipped
            byInference _ byComputing
    byFound _ byComputing

--| `locate` says the instructions don't fix where a location is only when they don't: for every
--| place, some placement obeys every instruction and puts the location there.
theorem locateAmbiguous ∀ (instructions: List Instruction) (location: LocationName)
    (answered: Fail.toResult (() => locate instructions location)
      = Err "the instructions don't fix where ${location.value} is") (wanted: Place):
    ∃ (other: Placement) => (∀ (instruction ∈ instructions) => other.Satisfies instruction) ∧ other location = wanted :=
  let problem := locationsProblem instructions
  let equations := instructions.map (.equation)
  let names := problem.variables
  let system := Constraint.linearSystem equations
  let inSystem: system ∈ problem.constraints :=
    List.memAppendRight system (equations.map Constraint.linear) [system] (Inl byComputing)
  let keysNamed: ∀ (e ∈ equations) (name ∈ e.terms.keys) => name ∈ problem.variables := e member name inKeys =>
    (Set.containsFromListIff _ name).backward
      ((List.memFlatMap (.terms.keys) name equations).backward (e, member, inKeys))
  let byFound: ∀ (f: Option (Nat, Instruction)) => instructions.withIndex.find (.snd.impossible) = f
    → ∃ (other: Placement) => (∀ (instruction ∈ instructions) => other.Satisfies instruction)
      ∧ other location = wanted :=
    f found =>
      match f with
        | Some (index, instruction) =>
          Void.impossible
            (notDontFix location _
              (Eq.cong failureOf
                (Eq.trans (locateFound instructions location index instruction found).flipped answered))
              byComputing)
        | None =>
          let byInference: ∀ (inference: Inference LocationName Place) => problem.deduce = inference
            → ∃ (other: Placement) => (∀ (instruction ∈ instructions) => other.Satisfies instruction)
              ∧ other location = wanted :=
            inference d =>
              match inference with
                | Deduced known =>
                  let result := Eq.trans (locateDeduced instructions location known found d).flipped answered
                  match g: known.get location with
                    | None =>
                      if named: location ∈ names then
                        let inVariables: location ∈ problem.variables := named
                        let (s, changed, next, narrowed, final, applied, sameHas, wfS, _, keeps, _, same) :=
                          ConstraintProblem.deduceRan problem known d system inSystem _
                            (Inl byComputing)
                            location
                            ((List.memUnique location _).backward
                              ((Set.containsFromListIff _ location).forward inVariables))
                        let declared: ∀ (name ∈ system.scope) => s.Has name := name member =>
                          (sameHas name).backward
                            ((ConstraintProblem.storeHas problem name).backward
                              ((Set.containsFromListIff _ name).backward ((List.memUnique name _).forward member)))
                        let unsettled: ¬next.Settled location := settledNext =>
                          let (value, has) := Store.settledValue final location (keeps location settledNext)
                          let got: known.get location = Some value :=
                            rewrite <- same then
                              settledGetOf final problem.variables.toList location value inVariables.read has
                          Option.noneNotSome _ (Eq.trans g.flipped got)
                        let nonzero: ∀ (e ∈ equations) => NonzeroTerms e := e member =>
                          let (instruction, _, made) := List.memMapElim (.equation) e instructions member
                          rewrite <- made then Instruction.equationNonzero instruction
                        let (a, balanced, at) :=
                          Constraint.linearSystemFree equations nonzero _
                            (Inl byComputing)
                            s
                            changed
                            next
                            narrowed
                            applied
                            wfS
                            declared
                            location
                            ((List.memUnique location _).backward
                              ((Set.containsFromListIff _ location).forward inVariables))
                            unsettled
                            wanted
                        (name => valueOr a name, balancedObeys instructions a balanced, at)
                      else
                        let fresh: ∀ (e ∈ equations) => e.terms.get location = None := e member =>
                          match h: e.terms.get location with
                            | None => byComputing
                            | Some c =>
                              Void.impossible
                                (named
                                  (keysNamed e member location
                                    (Map.memKeysOfContains e.terms location (Map.containsOfGet e.terms location c h))))
                        let base: ∃ (a: Map LocationName Place) => ∀ (e ∈ equations) => Balanced a e :=
                          match v: problem.variables.toList with
                            | [y, ..rest] =>
                              let inY: y ∈ problem.variables :=
                                (Set.memToList problem.variables y).forward (rewrite v then Inl byComputing)
                              let (s, changed, next, narrowed, _, applied, sameHas, _) :=
                                ConstraintProblem.deduceRan problem known d system inSystem _
                                  (Inl byComputing)
                                  y
                                  ((List.memUnique y _).backward ((Set.containsFromListIff _ y).forward inY))
                              let declared: ∀ (name ∈ system.scope) => s.Has name := name member =>
                                (sameHas name).backward
                                  ((ConstraintProblem.storeHas problem name).backward
                                    ((Set.containsFromListIff _ name).backward
                                      ((List.memUnique name _).forward member)))
                              Constraint.linearSystemRan equations _
                                (Inl byComputing)
                                s
                                changed
                                next
                                narrowed
                                applied
                                declared
                                y
                                ((List.memUnique y _).backward ((Set.containsFromListIff _ y).forward inY))
                            | [] => (
                              Map.empty,
                              e member =>
                                let (instruction, inInstructions, made) :=
                                  List.memMapElim (.equation) e instructions member
                                let noTerms: e.terms.toList = [] := match t: e.terms.toList with
                                  | [] => byComputing
                                  | [(key, c), ..more] =>
                                    let inKeys: key ∈ e.terms.keys :=
                                      Map.memKeysOfContains e.terms key
                                        (Map.containsOfMemToList e.terms key
                                          (key, c)
                                          (rewrite t then Inl byComputing)
                                          byComputing)
                                    let named := keysNamed e member key inKeys
                                    let inList: key ∈ problem.variables.toList :=
                                      (Set.memToList problem.variables key).backward named
                                    Void.impossible (rewrite v at inList then inList)
                                let empty: e.terms.isEmpty = True := rewrite Map.sizeToList e.terms, noTerms
                                let (position, at) := List.getOfMem instructions instruction inInstructions
                                let possible: instruction.impossible = False :=
                                  List.findNoneFails instructions.withIndex
                                    (.snd.impossible)
                                    found
                                    (position, instruction)
                                    ((List.memWithIndex instructions position instruction).backward at)
                                let possibleHere: (e.terms.isEmpty && ((e.constant != Add.zero): Bool)) = False :=
                                  rewrite <- made then possible
                                let rest: ((e.constant != Add.zero): Bool) = False :=
                                  rewrite empty at possibleHere then possibleHere
                                let zero: e.constant = Add.zero := match z: e.constant == Add.zero with
                                  | True => DecEq.sound z
                                let zeroTotal: termsTotal Map.empty Add.zero e.terms.toList = Add.zero :=
                                  rewrite noTerms
                                Eq.trans zeroTotal zero.flipped
                            )
                        let (start, balancedStart) := base
                        let a := start.insert location wanted
                        let balanced: ∀ (e ∈ equations) => Balanced a e := e member =>
                          balancedInsertFresh start e location wanted (fresh e member) (balancedStart e member)
                        (
                          name => valueOr a name,
                          balancedObeys instructions a balanced,
                          rewrite Map.getInsert location wanted start
                        )
                | Conflict conflicted constraint =>
                  let (message, err, starts) := locateConflictFails instructions location conflicted constraint found d
                  Void.impossible
                    (notDontFix location message (Eq.cong failureOf (Eq.trans err.flipped answered)) starts)
          byInference problem.deduce byComputing
  byFound _ byComputing
