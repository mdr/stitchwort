import Std (List)

-- The rule's own literal takes its type only from the let's waiting `.snd`
-- (the lemma is generic), so settling the rule defaults it before the
-- `.snd` is resumed.
theorem litGenericAnnotated ∀ (x: (Nat, Int))
    (wrap: ∀ [a: Type] (n: a) => [n].length = 1)
    (p: Nat → Prop) (h: p 1):
    p [x.snd + 1].length :=
  let get := (e: (Nat, Int)) => e.snd
  rewrite wrap (get x + 1) then h
