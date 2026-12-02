namespace CostPilot.Texts

import Std (List, Text, Nat, Eq)

-- These time functions are written by hand: they charge `++` what the
-- runtime does (D3873), which a derived `f.time` can't until stage 4 gives
-- natives their charges. `concatRight.time`, derived, counts the calls of
-- `Text.append`'s definition instead (the cost audit compares both).

--| The characters in all the texts together.
def totalLength: List Text → Nat
  | [] => 0
  | [part, ..rest] => part.length + totalLength rest

--| What `a ++ b` costs when a program runs: it copies both texts into a new
--| buffer (`crates/rt/src/prims.rs`), so one call, plus a step per character of each.
def appendTime (a b: Text): Nat := a.length + b.length + 1

--| What `Text.concat parts` costs when a program runs: one buffer of the total length.
def concatTime (parts: List Text): Nat := totalLength parts + parts.length + 1

theorem concatTimeIs ∀ (parts: List Text): concatTime parts = totalLength parts + parts.length + 1 := byComputing

--| Join by appending each part before the join of the rest.
def concatRight: List Text → Text
  | [] => ""
  | [part, ..rest] => Text.append part (concatRight rest)

--| Calls made by `concatRight parts`, with each `++` charged what the runtime charges.
def concatRightTime: List Text → Nat
  | [] => 1
  | [part, ..rest] => concatRightTime rest + appendTime part (concatRight rest) + 1

--| Join by appending each part after what has been joined so far.
def concatLeftOnto: (joined: Text) → List Text → Text
  | joined, [] => joined
  | joined, [part, ..rest] => concatLeftOnto (Text.append joined part) rest

--| Calls made by `concatLeftOnto joined parts`.
def concatLeftOntoTime: (joined: Text) → List Text → Nat
  | _, [] => 1
  | joined, [part, ..rest] => concatLeftOntoTime (Text.append joined part) rest + appendTime joined part + 1

theorem lengthConcatRight ∀ (parts: List Text): (concatRight parts).length = totalLength parts := match parts with
  | [] => byComputing
  | [part, ..rest] => arithmetic [lengthConcatRight rest, Text.lengthAppend part (concatRight rest)]

--| With the runtime's cost for `++`, quadratic in general: each part is copied once
--| for every part before it. The product is in the statement so it says what grows.
theorem concatRightTimeBound ∀ (parts: List Text):
    concatRightTime parts ≤ totalLength parts + 2 * parts.length + 1 + parts.length * totalLength parts :=
  match parts with
    | [] => byComputing
    | [part, ..rest] =>
      arithmetic [
        concatRightTimeBound rest,
        lengthConcatRight rest,
        Nat.mulDistribLeft rest.length part.length (totalLength rest)
      ]

--| Public form of [`concatRightTimeBound`]: at most `c · (parts + 1) · (characters + 1) + d` calls.
theorem concatRightTimeAtMost: ∃ (c d: Nat) => ∀ (parts: List Text) => concatRightTime parts
      ≤ c * ((parts.length + 1) * (totalLength parts + 1)) + d :=
  Witness 2
    (Witness 0 (parts =>
      arithmetic [
        concatRightTimeBound parts,
        Nat.mulSucc (parts.length + 1) (totalLength parts),
        Nat.mulDistribRight parts.length 1 (totalLength parts + 1)
      ]))

theorem totalLengthReplicate ∀ (n: Nat) (part: Text): totalLength (List.replicate n part) = n * part.length :=
  match n with
    | 0 => byComputing
    | Succ k => arithmetic [totalLengthReplicate k part, Nat.mulDistribRight k 1 part.length]

--| Joining `n` copies of a ten-character text one `++` at a time costs `5n² + 7n + 1`.
theorem concatRightTimeReplicate ∀ (n: Nat):
    concatRightTime (List.replicate n "abcdefghij") = 5 * (n * n) + 7 * n + 1 :=
  match n with
    | 0 => byComputing
    | Succ k =>
      arithmetic [
        concatRightTimeReplicate k,
        lengthConcatRight (List.replicate k "abcdefghij"),
        totalLengthReplicate k "abcdefghij",
        Nat.mulDistribRight k 1 k,
        Nat.mulSucc k k
      ]

--| Joining ten-character texts with `++` is quadratic in how many there are.
theorem concatRightTimeQuadratic ∀ (n: Nat): 5 * (n * n) ≤ concatRightTime (List.replicate n "abcdefghij") :=
  arithmetic [concatRightTimeReplicate n]

--| `concatLeftOnto joined` over `n` copies of a ten-character text costs `n · |joined| + 5n² + 7n + 1`.
theorem concatLeftOntoTimeReplicate ∀ (n: Nat) (joined: Text):
    concatLeftOntoTime joined (List.replicate n "abcdefghij") = n * joined.length + 5 * (n * n) + 7 * n + 1 :=
  match n with
    | 0 => byComputing
    | Succ k =>
      let grown := Eq.cong (m => k * m) (Text.lengthAppend joined "abcdefghij")
      arithmetic [
        concatLeftOntoTimeReplicate k (Text.append joined "abcdefghij"),
        Text.lengthAppend joined "abcdefghij",
        grown,
        Nat.mulDistribRight k 1 joined.length,
        Nat.mulDistribRight k 1 k,
        Nat.mulSucc k k,
        Nat.mulDistribLeft k joined.length 10
      ]

--| What `Text.concat` costs for the same input: linear, where both `++` folds are quadratic.
theorem concatTimeReplicate ∀ (n: Nat): concatTime (List.replicate n "abcdefghij") = 11 * n + 1 :=
  arithmetic [totalLengthReplicate n "abcdefghij", List.lengthReplicate "abcdefghij" n]

test "concatRightTime on three ten-character parts" := concatRightTime (List.replicate 3 "abcdefghij") == 5 * 9 + 21 + 1
