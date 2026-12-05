-- Day 5's lemmas from aoc/src/Aoc/Year2025/Day05/Proofs/Part2.sw, rewritten with `arithmetic`.

import Std (Nat, Bool, Void, List, Eq)

type Range = { from: Nat, to: Nat }

def Range.contains (r: Range) (id: Nat): Bool := r.from ≤ id ∧ id ≤ r.to

def absorb (merged: List Range) (r: Range): List Range := match merged with
  | [] => [r]
  | [last, ..earlier] =>
    if r.from ≤ last.to + 1 then [{ from = last.from, to = Nat.max last.to r.to }, ..earlier] else [r, ..merged]

def covered (rs: List Range) (id: Nat): Bool := rs.any (r => r.contains id)

def Below (b: Nat) (rs: List Range): Prop := ∀ (id: Nat) => covered rs id = True → id < b

def Stacked: List Range → Prop
  | [] => Unit
  | [m, ..rest] => Below m.from rest ∧ Stacked rest

def LoAtMost (b: Nat): List Range → Prop
  | [] => Unit
  | [last, .._] => last.from ≤ b

theorem absorbLo ∀ (r: Range) (b: Nat)
    (h: r.from ≤ b) (merged: List Range)
    (ok: LoAtMost r.from merged):
    LoAtMost b (absorb merged r) :=
  match merged with
    | [] => h
    | [last, ..earlier] =>
      match e: Nat.leq r.from (last.to + 1) with
        | True => arithmetic
        | False => h

theorem absorbStacked ∀ (r: Range) (merged: List Range)
    (ok: LoAtMost r.from merged)
    (s: Stacked merged):
    Stacked (absorb merged r) :=
  match merged, s with
    | [], s => Both (id h => cases) Trivial
    | [last, ..earlier], Both b rest =>
      match e: Nat.leq r.from (last.to + 1) with
        | True => Both b rest
        | False =>
          Both
            (id h =>
              match i: last.contains id with
                | True => arithmetic
                | False => arithmetic [b id h])
            (Both b rest)

theorem topGe ∀ (z: Nat) (rs: List Range): z ≤ rs.foldLeft z (m r => Nat.max m r.to) := match rs with
  | [] => Nat.leRefl z
  | [r, ..rs] => arithmetic [Nat.leMaxLeft z r.to, topGe (Nat.max z r.to) rs]

theorem coveredTop ∀ (z: Nat) (rs: List Range) (id: Nat)
    (h: covered rs id = True):
    id ≤ rs.foldLeft z (m r => Nat.max m r.to) :=
  match rs with
    | [r, ..rs] =>
      match e: r.contains id with
        | True => arithmetic [Nat.leMaxRight z r.to, topGe (Nat.max z r.to) rs]
        | False => coveredTop (Nat.max z r.to) rs id h

theorem mergedContains ∀ (a r: Range) (id: Nat)
    (h1: a.from ≤ r.from)
    (h2: r.from ≤ a.to + 1):
    Range.contains { from = a.from, to = Nat.max a.to r.to } id = (a.contains id ∨ r.contains id) :=
  match t: Nat.leq a.from id, i: Nat.leq id a.to with
    | True, True => arithmetic [Nat.leMaxLeft a.to r.to]
    | True, False =>
      Eq.trans (Nat.leqMaxAbove id a.to r.to i.read) (Eq.flipped (Nat.betweenFrom r.from r.to id arithmetic))
    | False, _ => Eq.flipped (Nat.betweenBelow r.from r.to id arithmetic)
