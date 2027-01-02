-- A budget that is large enough changes nothing.
namespace Jobs.Proofs
import Jobs (..)
import Std (Effect, Nat)
import Std.Effect.AlwaysTreeOf (AlwaysCall)

theorem budgetEnoughTree ∀ (world: World) (used budget: Nat) (prog: () → {Clock, Log, Work} a)
    (tree: Effect.AlwaysTree (_ => Unit) (prog ()))
    (enough: used + (simulate world prog).fst.worked ≤ budget + world.worked):
    simulate world (() => budgetedFrom used budget prog)
      = (
        (simulate world prog).fst,
        { used = used + (simulate world prog).fst.worked - world.worked, result = Some (simulate world prog).snd }
      ) :=
  match reify prog with
    | return _ => rewrite (arithmetic: used + world.worked - world.worked = used)
    | Clock.now (), rest =>
      match tree with
        | AlwaysCall later => budgetEnoughTree world used budget (() => rest world.clock) (later world.clock) enough
    | Clock.wait time, rest =>
      match tree with
        | AlwaysCall later => budgetEnoughTree (world.wait time) used budget (() => rest ()) (later ()) enough
    | Log.say event, rest =>
      match tree with
        | AlwaysCall later => budgetEnoughTree (world.note event) used budget (() => rest ()) (later ()) enough
    | Work.attempt (job, number), rest =>
      match tree with
        | AlwaysCall later =>
          let result := caught (() => doJob job number)
          let after := (simulate (world.work job.duration) (() => rest result)).fst
          let grows: world.worked + job.duration ≤ after.worked :=
            (simulateLater (world.work job.duration) (() => rest result)).worked
          let spent: used + after.worked ≤ budget + world.worked := enough
          let fits: (used + job.duration > budget) = False := arithmetic
          let same: used + job.duration + after.worked - (world.worked + job.duration)
            = used + after.worked - world.worked :=
            arithmetic
          let others :=
            budgetEnoughTree
              (world.work job.duration)
              (used + job.duration)
              budget
              (() => rest result)
              (later result)
              (arithmetic)
          rewrite fits, <- same then others

theorem budgetEnough ∀ (world: World) (budget: Nat) (prog: () → {Clock, Log, Work} a)
    (enough: (simulate world prog).fst.worked ≤ budget + world.worked):
    simulate world (() => budgeted budget prog)
      = (
        (simulate world prog).fst,
        { used = (simulate world prog).fst.worked - world.worked, result = Some (simulate world prog).snd }
      ) :=
  budgetEnoughTree world 0 budget prog (Effect.Always.tree (_ => Unit) (prog ()) (Effect.alwaysUnit (prog ()))) enough
