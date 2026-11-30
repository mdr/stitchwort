namespace Probe.St3

--| `modify` as an operation: the handler applies `f` to the state it holds,
--| so the state isn't shared with the computation while it changes.
ability Store (s: Type) where
  get: () → {Store s} s
  put: s → {Store s} ()
  modify: (s → s) → {Store s} ()

def Store.run (init: s) (prog: () → {Store s | e} a): {e} Pair a s :=
  let go: s → {e} Pair a s :=
    handle prog() with
      | return x => st => (x, st)
      | Store.get u, k => st => k st st
      | Store.put st2, k => st => k () st2
      | Store.modify f, k => st => k () (f st)
  go init

theorem modifyGet ∀ (f: s → s) (init: s): Store.run init (() => (Store.modify f; Store.get())) = (f init, f init) :=
  byComputing
