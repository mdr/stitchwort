--| Made-up graphs, each compared with a slow and plain reading of the rules.
namespace Mk.Tests
import Mk (..)
import Std (List, Nat, Set, Text)

--| Knuth's MMIX generator: the next state of a stream of numbers.
def nextRandom (state: Nat): Nat := (state * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

--| `count` numbers below `limit`, and the state after them.
def numbers (limit: Nat): (count state: Nat) → (List Nat, Nat)
  | 0, state => ([], state)
  | Succ more, state =>
    let next := nextRandom state
    let (rest, after) := numbers limit more next
    ([next / 4294967296 % limit, ..rest], after)

--| A graph of at most `size` targets among `size + 2` names, each with up to
--| two needs, and stamps for most names.
def made (size seed: Nat): (Graph, Stamps) :=
  let (drawn, after) := numbers (size + 2) (size * 3) seed
  let (times, _) := numbers 6 (size + 2) after
  let rules :=
    drawn.chunksOf 3
      |> .filterMap (match some
        | [name, one, two] if name < size => ("n${name}", [if one != 0 => "n${one}", if two % 2 == 0 => "n${two}"]))
  let stamps := times.withIndex.filterMap (match some | (name, time) if time != 0 => ("n${name}", time))
  (rules.toMap, stamps.toMap)

--| What `from` needs in at most `steps + 1` steps.
def reached (graph: Graph) (from: Text): (steps: Nat) → Set Text
  | 0 => (graph.needs from).toSet
  | Succ steps => (graph.needs from).foldLeft (graph.needs from).toSet (all need => all ∪ reached graph need steps)

def staleBySpec (graph: Graph) (stamps: Stamps) (name: Text): (steps: Nat) → Bool
  | 0 => (stamps.get name).isNone
  | Succ steps =>
    match stamps.get name with
      | None => True
      | Some time => (graph.needs name).any (need =>
        (stamps.get need).any (changed => time < changed) || staleBySpec graph stamps need steps)

def isCycle (graph: Graph) (cycle: List Text): Bool :=
  !cycle.isEmpty && cycle.zip (cycle.drop 1 ++ cycle.take 1) |> .all ((name, next) => next ∈ graph.needs name)

def eachAfterNeeds (graph: Graph) (before: List Text): (order: List Text) → Bool
  | [] => True
  | [name, ..rest] =>
    name ∉ before
      && (graph.needs name).all (need => need ∉ graph || need ∈ before)
      && eachAfterNeeds graph [name, ..before] rest

def agrees (size seed: Nat): Bool :=
  let (graph, stamps) := made size seed
  graph.keys.all (target =>
    let needed := (reached graph target size).insert target
    let loops := needed.toList.any (name => name ∈ reached graph name size)
    match graph.plan target with
      | Looped cycle => loops && isCycle graph cycle
      | Finished done =>
        !loops
          && done.order.toSet == needed.filter (name => name ∈ graph)
          && eachAfterNeeds graph [] done.order
          && done.stale graph stamps Set.empty == done.order.filter (name => staleBySpec graph stamps name size)
          && ((done.why graph stamps Set.empty target).isEmpty == !(target ∈ done.stale graph stamps Set.empty))
          && (done.levels graph).concat.toSet == done.order.toSet
          && (done.levels graph).all (group => group.all (one => group.all (other => other ∉ reached graph one size))))

def loopsIn (size seed: Nat): Bool := (made size seed).fst.cycle.isSome

test "small graphs agree with the plain reading" := (0 ..< 300).all (agrees 4)
test "larger ones too" := (1000 ..< 1200).all (agrees 7)
test "some of them have a cycle and some have none" :=
  let looping := (1000 ..< 1200).count (loopsIn 7)
  20 < looping ∧ looping < 180
