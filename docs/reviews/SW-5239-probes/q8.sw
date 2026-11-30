import Std (List)

-- The rule's own literal takes its type from the let's waiting `.snd`.
theorem lit ∀ (x: (Nat, Int)) (lemma: ∀ (n: Int) => n + 0 = n): (x.snd + 1) + 0 = x.snd + 1 :=
  let get := e => e.snd
  rewrite lemma (get x + 1)
