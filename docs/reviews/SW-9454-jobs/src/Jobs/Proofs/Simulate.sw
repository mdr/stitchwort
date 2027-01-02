-- What the pretend world does with any program.
namespace Jobs.Proofs
import Jobs (..)
import Jobs.Spec (NewestFirst)
import Std (Effect, List, Nat)
import Std.Effect.AlwaysTreeOf (AlwaysCall)

-- A program and then another: the second starts in the world that the first leaves.
theorem simulateThenTree ∀ (world: World) (first: () → {Clock, Log, Work} a) (next: a → {Clock, Log, Work} b)
    (tree: Effect.AlwaysTree (_ => Unit) (first ())):
    simulate world (() => next (first ()))
      = simulate (simulate world first).fst (() => next (simulate world first).snd) :=
  match reify first with
    | return _ => byComputing
    | Clock.now (), rest =>
      match tree with
        | AlwaysCall later => simulateThenTree world (() => rest world.clock) next (later world.clock)
    | Clock.wait time, rest =>
      match tree with
        | AlwaysCall later => simulateThenTree (world.wait time) (() => rest ()) next (later ())
    | Log.say event, rest =>
      match tree with
        | AlwaysCall later => simulateThenTree (world.note event) (() => rest ()) next (later ())
    | Work.attempt (job, number), rest =>
      let result := caught (() => doJob job number)
      match tree with
        | AlwaysCall later => simulateThenTree (world.work job.duration) (() => rest result) next (later result)

theorem simulateThen ∀ (world: World) (first: () → {Clock, Log, Work} a) (next: a → {Clock, Log, Work} b):
    simulate world (() => next (first ()))
      = simulate (simulate world first).fst (() => next (simulate world first).snd) :=
  simulateThenTree world first next (Effect.Always.tree (_ => Unit) (first ()) (Effect.alwaysUnit (first ())))

-- From one world to a later one: the clock has moved by what was worked and what was waited.
type Later (before after: World): Prop = {
  worked: before.worked ≤ after.worked,
  waited: before.waited ≤ after.waited,
  clock: after.clock + before.worked + before.waited = before.clock + after.worked + after.waited
}

theorem simulateLaterTree ∀ (world: World) (prog: () → {Clock, Log, Work} a)
    (tree: Effect.AlwaysTree (_ => Unit) (prog ())):
    Later world (simulate world prog).fst :=
  match reify prog with
    | return _ => { worked = arithmetic, waited = arithmetic, clock = arithmetic }
    | Clock.now (), rest =>
      match tree with
        | AlwaysCall later => simulateLaterTree world (() => rest world.clock) (later world.clock)
    | Clock.wait time, rest =>
      match tree with
        | AlwaysCall later =>
          let after := simulateLaterTree (world.wait time) (() => rest ()) (later ())
          { worked = arithmetic, waited = arithmetic, clock = arithmetic }
    | Log.say event, rest =>
      match tree with
        | AlwaysCall later =>
          let after := simulateLaterTree (world.note event) (() => rest ()) (later ())
          { worked = after.worked, waited = after.waited, clock = after.clock }
    | Work.attempt (job, number), rest =>
      match tree with
        | AlwaysCall later =>
          let result := caught (() => doJob job number)
          let after := simulateLaterTree (world.work job.duration) (() => rest result) (later result)
          { worked = arithmetic, waited = arithmetic, clock = arithmetic }

theorem simulateLater ∀ (world: World) (prog: () → {Clock, Log, Work} a): Later world (simulate world prog).fst :=
  simulateLaterTree world prog (Effect.Always.tree (_ => Unit) (prog ()) (Effect.alwaysUnit (prog ())))

theorem newestFirstLater ∀ (time later: Nat) (entries: List Entry)
    (ordered: NewestFirst time entries)
    (after: time ≤ later):
    NewestFirst later entries :=
  match entries with
    | [] => ()
    | [entry, ..older] => Both (arithmetic) ordered.right

theorem simulateOrderedTree ∀ (world: World) (prog: () → {Clock, Log, Work} a)
    (tree: Effect.AlwaysTree (_ => Unit) (prog ()))
    (ordered: NewestFirst world.clock world.log):
    NewestFirst (simulate world prog).fst.clock (simulate world prog).fst.log :=
  match reify prog with
    | return _ => ordered
    | Clock.now (), rest =>
      match tree with
        | AlwaysCall later => simulateOrderedTree world (() => rest world.clock) (later world.clock) ordered
    | Clock.wait time, rest =>
      match tree with
        | AlwaysCall later =>
          simulateOrderedTree
            (world.wait time)
            (() => rest ())
            (later ())
            (newestFirstLater world.clock (world.clock + time) world.log ordered arithmetic)
    | Log.say event, rest =>
      match tree with
        | AlwaysCall later =>
          simulateOrderedTree (world.note event) (() => rest ()) (later ()) (Both (Nat.leRefl world.clock) ordered)
    | Work.attempt (job, number), rest =>
      match tree with
        | AlwaysCall later =>
          let result := caught (() => doJob job number)
          simulateOrderedTree
            (world.work job.duration)
            (() => rest result)
            (later result)
            (newestFirstLater world.clock (world.clock + job.duration) world.log ordered arithmetic)

theorem simulateOrdered ∀ (world: World) (prog: () → {Clock, Log, Work} a)
    (ordered: NewestFirst world.clock world.log):
    NewestFirst (simulate world prog).fst.clock (simulate world prog).fst.log :=
  simulateOrderedTree world prog (Effect.Always.tree (_ => Unit) (prog ()) (Effect.alwaysUnit (prog ()))) ordered
