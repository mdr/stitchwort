import Std (List)

theorem litAnnotated ∀ (x: (Nat, Int)) (lemma: ∀ (n: Int) => n + 0 = n): (x.snd + 1) + 0 = x.snd + 1 :=
  let get := (e: (Nat, Int)) => e.snd
  rewrite lemma (get x + 1)
