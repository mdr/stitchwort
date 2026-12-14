# E-REWRITE-MOTIVE: The goal with the occurrence replaced doesn't type-check

`rewrite` replaces every occurrence of the rule's left side in the goal (or in the type after `at`), and the result must be a well-formed proposition: the goal with that subterm replaced by a variable, and an equation saying the two are equal, has to check. When the occurrence's own type mentions it — a proof `d ≠ 0` that `g d` carries — replacing `d` leaves that proof about the old term and the motive is ill-typed, which the message reports with the checker's complaint. When the usual motive is ill-formed, `rewrite` tries once more with each proof written in the goal as an argument of a definition, at a proof parameter whose type the rewrite changes, carried along the rule to the type its place then wants: with `e: f n = Some m`, `rewrite e` turns `Some ((f n).get (h n)) = f n` into `Some ((Some m).get …) = Some m`, the `h n` carried to `Some m ≠ None`. Any two proofs of one proposition are the same to the kernel, so the goal is unchanged by it. Data in such a place is never carried (`t: Tagged (g n)` where `two (g n) t` would want a `Tagged x`): what the rewritten goal says would no longer be about it, and that is still this error, with a note naming the data argument and the definition whose parameter's type it fails to match (`t`, an argument of `two`). Nor is a proof passed to a local function, such as `g` below, whose parameter types aren't a definition's. Rewrite a term whose type doesn't depend on it, or state the step so that it doesn't abstract over the occurrence's type.

```sw broken
def bad (g: (d: Nat) → [auto ok: d ≠ 0] → Nat) (d: Nat) (e: Nat) (k: d = e) [auto p: d ≠ 0] (h: g d = 1): Nat :=
  let h2 := rewrite k at h
  0
```

```sw fixed
def good (g: Nat → Nat) (d: Nat) (e: Nat) (k: d = e) (h: g d = 1): g e = 1 :=
  rewrite <- k then h
```
