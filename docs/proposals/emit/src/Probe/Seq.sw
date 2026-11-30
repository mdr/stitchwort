namespace Probe.Seq

import Std (Eq, List, Effect)
import Std.Effect.AlwaysTreeOf (AlwaysCall)
import Probe.Emit (Emit)

--| Emitting from `t` and then `u` collects `t`'s items, then `u`'s.
theorem itemsThen ∀ (t u: () → {Emit Nat} ())
    (tree: Effect.AlwaysTree (x => Unit) (t ())):
    Emit.items (() => (t (); u ())) = List.append (Emit.items t) (Emit.items u) :=
  match reify t with
    | return _ => byComputing
    | Emit.emit y, k =>
      match tree with
        | AlwaysCall later => Eq.cong (Cons y) (itemsThen (() => k ()) u (later ()))

--| The same, for any `t`: every computation has a tree.
theorem itemsAppend ∀ (t u: () → {Emit Nat} ()):
    Emit.items (() => (t (); u ())) = List.append (Emit.items t) (Emit.items u) :=
  itemsThen t u (Effect.Always.tree (x => Unit) (t ()) (Effect.alwaysUnit (t ())))
