--| The program's links are the puzzle's connections: `other` is a neighbour
--| of `one` exactly when the map connects them (`linkedIff`), either way
--| round, and the computers with neighbours are the computers on the map
--| (`hasLinksIff`). Std's `UndirectedGraph.neighboursFromEdges` does the
--| graph half; what is left is the map's own `connected` against the edge list.

namespace Aoc.Year2024.Day23.Proofs
import Aoc.Year2024.Day23 (..)
import Aoc.Year2024.Day23.Spec (..)
import Std (And, Bool, DecEq, Eq, Exists, Iff, List, Option, Or, Pair, Set, UndirectedGraph)

--| The network's edges, read either way, are the map's connections.
theorem edgesIff ∀ (network: Network) (one other: Computer):
    (((one, other) ∈ network.edges) ∨ ((other, one) ∈ network.edges)) ↔ (connected network one other = True) :=
  {
    forward = match
      | Inl listed =>
        Exists.elim (List.memMapElim (c => (c.one, c.other)) (one, other) network.connections listed) (pair both =>
          match pair with
            | { one = start, other = end } =>
              let startIs: start = one := Eq.cong Pair.fst both.right
              let endIs: end = other := Eq.cong Pair.snd both.right
              Witness { one = start, other = end }
                (Both both.left (Inl (rewrite startIs, endIs then DecEq.refl ({ one = one, other = other })))))
      | Inr listed =>
        Exists.elim (List.memMapElim (c => (c.one, c.other)) (other, one) network.connections listed) (pair both =>
          match pair with
            | { one = start, other = end } =>
              let startIs: start = other := Eq.cong Pair.fst both.right
              let endIs: end = one := Eq.cong Pair.snd both.right
              Witness { one = start, other = end }
                (Both both.left (Inr (rewrite startIs, endIs then DecEq.refl ({ one = other, other = one }))))),
    backward = joined =>
      let Witness pair (Both listed matches) := joined
      let mapped := List.memMap network.connections pair listed (c => (c.one, c.other))
      match matches with
        | Inl same => Inl (rewrite same.read at mapped)
        | Inr swapped => Inr (rewrite swapped.read at mapped)
  }

--| `other` is a neighbour of `one` exactly when the map connects them.
theorem linkedIff ∀ (network: Network) (one other: Computer):
    (other ∈ network.links.neighbours one) ↔ (connected network one other = True) :=
  Iff.trans (UndirectedGraph.neighboursFromEdges network.edges one other) (edgesIff network one other)

--| A computer in a connection is on the map.
theorem connectedComputer ∀ (network: Network) (one other: Computer)
    (joined: connected network one other = True):
    one ∈ computers network :=
  let Witness pair (Both listed matches) := joined
  match matches with
    | Inl same =>
      List.memFlatMapIntro
        ((pair: Connection) => [pair.one, pair.other])
        ({ one = one, other = other })
        one
        network.connections
        (rewrite <- same.read then listed)
        (Inl byComputing)
    | Inr swapped =>
      List.memFlatMapIntro
        ((pair: Connection) => [pair.one, pair.other])
        ({ one = other, other = one })
        one
        network.connections
        (rewrite <- swapped.read then listed)
        (Inr (Inl byComputing))

--| A computer on the map has a neighbour.
theorem computerConnected ∀ (network: Network) (computer: Computer)
    (onMap: computer ∈ computers network):
    Exists Computer (other => connected network computer other = True) :=
  List.anyElim
    ((pair: Connection) => computer ∈ [pair.one, pair.other])
    (Exists Computer (other => connected network computer other = True))
    network.connections
    (List.memFlatMapElim ((pair: Connection) => [pair.one, pair.other]) computer network.connections onMap)
    (pair listed named =>
      match pair with
        | { one = start, other = end } =>
          match named with
            | Inl first =>
              Witness end
                (Witness { one = start, other = end }
                  (Both listed (Inl (rewrite first then DecEq.refl ({ one = computer, other = end })))))
            | Inr (Inl second) =>
              Witness start
                (Witness { one = start, other = end }
                  (Both listed (Inr (rewrite second then DecEq.refl ({ one = start, other = computer })))))
            | Inr (Inr none) => none.impossible)

--| The computers with links are the computers on the map.
theorem hasLinksIff ∀ (network: Network) (computer: Computer):
    (computer ∈ network.links.vertices) ↔ (computer ∈ computers network) :=
  {
    forward = keyed =>
      Exists.elim ((UndirectedGraph.verticesFromEdges network.edges computer).forward keyed) (other listed =>
        connectedComputer network computer other ((edgesIff network computer other).forward listed)),
    backward = onMap =>
      Exists.elim (computerConnected network computer onMap) (other joined =>
        (UndirectedGraph.verticesFromEdges network.edges computer).backward
          (Witness other ((edgesIff network computer other).backward joined)))
  }
