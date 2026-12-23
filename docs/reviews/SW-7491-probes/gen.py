"""gen.py LADDER OUT: writes seven variants into OUT, each the natural program with only its lists gone
and nothing else improved, as an optimiser would do it. LADDER holds gen_disk.py's files.
  disk-l1.sw  disk-d0 with part 2's `toList |> filterMap |> minBy` as one walk of the map
              (an Option and a Span are still made for each entry that fits, which disk-d1 avoids)
  disk-l2.sw  disk-l1 with part 1's `replicate .. ++ ..` writing straight onto what follows
  dij-l1.sw   dij-m0 with a vertex's neighbours relaxed as they are found, through the same functions
  dij-l2.sw   the same from dij-m2, whose cost table is called by name
  dij-l3.sw   dij-l2 with the two filterMaps joined first, so an edge has one test
  dij-l4.sw   dij-l2 with its tests kept inside the loop's own body (the elaborator makes a function of
              a match on a call's result, which a pass working on lowered code would not)
  disk-l3.sw  disk-l1's search as a pass would have to leave it with std's minBy unchanged: a stack of
              trees still to walk, the first element found by one loop and the rest by another"""
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
ladder, out = sys.argv[1:3]
def once(text, old, new):
    assert text.count(old) == 1, (text.count(old), old)
    return text.replace(old, new)
def write(name, text): open(os.path.join(out, name), "w").write(text)

d0 = open(os.path.join(ladder, "disk-d0.sw")).read()
l1 = once(d0, "def FreeSpace.leftmostFit", """def leastStart (best: Option Span) (found: Option Span): Option Span := match found with
  | None => best
  | Some span =>
    match best with
      | None => Some span
      | Some current => if span.start < current.start then Some span else best

def FreeSpace.leftmostFit""")
l1 = once(l1, """  free.toList
    |> .filterMap (entry =>
      if length <= entry.fst then entry.snd.min |> .map (start => ({ start, length = entry.fst }: Span)) else None)
    |> .minBy .start
""", """  free.foldLeft (None: Option Span) (best size starts =>
    leastStart best (if length <= size then starts.min |> .map (start => ({ start, length = size }: Span)) else None))
""")
write("disk-l1.sw", l1)
l2 = once(l1, "def blocksFrom", """def replicateOnto: (count: Nat) → (block: Block) → List Block → List Block
  | Zero, block, rest => rest
  | Succ count, block, rest => [block, ..replicateOnto count block rest]

def blocksFrom""")
l2 = once(l2, "List.replicate fileLength (FileBlock id) ++ List.replicate freeLength Free ++ blocksFrom (Succ id) rest",
  "replicateOnto fileLength (FileBlock id) (replicateOnto freeLength Free (blocksFrom (Succ id) rest))")
write("disk-l2.sw", l2)

m0 = open(os.path.join(here, "../SW-7482-probes/dij-m0.sw")).read()
j = once(m0, "def searchFrom ", """def relaxNear (graph: Graph Position) (costs: Costs Position t) (cost: Nat) (vertex: Position):
    (directions: List Direction) → (queue: Set (Nat, Position)) → (best: t) → (Set (Nat, Position), t)
  | [], queue, best => (queue, best)
  | [direction, ..rest], queue, best =>
    match vertex.step direction with
      | None => relaxNear graph costs cost vertex rest queue best
      | Some next =>
        match graph.stepCost next with
          | None => relaxNear graph costs cost vertex rest queue best
          | Some weight =>
            if improves costs best next (cost + weight) then
              relaxNear graph costs cost vertex rest
                (queue.insert (cost + weight, next))
                (costs.set best next (cost + weight))
            else relaxNear graph costs cost vertex rest queue best

def searchFrom """)
j = once(j, "relaxEdges costs cost (graph.edges vertex) rest best", "relaxNear graph costs cost vertex directions rest best")
j = once(j, "type Graph (v: Type) = { edges: v → List (v, Nat) }", "type Graph (v: Type) = { stepCost: v → Option Nat }")
j = once(j, "{ edges = position => stepEdges (boxStepCost height width cost) position }", "{ stepCost = boxStepCost height width cost }")
a, b = j.index("def stepEdges"), j.index("def boxStepCost"); j = j[:a] + j[b:]
a, b = j.index("def searchFrom "), j.index("def Numbering.entries")
j = (j[:a] + j[a:b].replace(" [auto ord: Ord v]", "").replace("Graph v", "Graph Position").replace("Costs v t", "Costs Position t")
     .replace("(Nat, v)", "(Nat, Position)").replace("List (v, Nat)", "List (Position, Nat)") + j[b:])
j = once(j, "def distances [auto ord: Ord v] (graph: Graph v) (numbering: Numbering v) (sources: List (v, Nat)): Map v Nat",
  "def distances (graph: Graph Position) (numbering: Numbering Position) (sources: List (Position, Nat)): Map Position Nat")
write("dij-l1.sw", j)

# dij-l2.sw: the same step from dij-m2, whose cost table is called by name.
m2 = open(os.path.join(here, "../SW-7482-probes/dij-m2.sw")).read()
k = once(m2, "def searchFrom ", """def relaxNear (graph: Graph) (height width cost: Nat) (vertex: Position):
    (directions: List Direction) → (queue: Set (Nat, Position)) → (best: Table) → (Set (Nat, Position), Table)
  | [], queue, best => (queue, best)
  | [direction, ..rest], queue, best =>
    match vertex.step direction with
      | None => relaxNear graph height width cost vertex rest queue best
      | Some next =>
        match graph.stepCost next with
          | None => relaxNear graph height width cost vertex rest queue best
          | Some weight =>
            if improves height width best next (cost + weight) then
              relaxNear graph height width cost vertex rest
                (queue.insert (cost + weight, next))
                (Table.set height width best next (cost + weight))
            else relaxNear graph height width cost vertex rest queue best

def searchFrom """)
k = once(k, "relaxEdges height width cost (graph.edges vertex) rest best", "relaxNear graph height width cost vertex directions rest best")
k = once(k, "type Graph = { edges: Position → List (Position, Nat) }", "type Graph = { stepCost: Position → Option Nat }")
k = once(k, "{ edges = position => stepEdges (boxStepCost height width cost) position }", "{ stepCost = boxStepCost height width cost }")
a, b = k.index("def stepEdges"), k.index("def boxStepCost"); k = k[:a] + k[b:]
write("dij-l2.sw", k)

# dij-l3.sw: dij-l2 with one test an edge: the two filterMaps are joined into one function first.
a, b = k.index("def relaxNear"), k.index("def searchFrom ")
q = k[:a] + """def edgeTo (graph: Graph) (vertex: Position) (direction: Direction): Option (Position, Nat) :=
  match vertex.step direction with
    | None => None
    | Some next => graph.stepCost next |> .map (cost => (next, cost))

def relaxNear (graph: Graph) (height width cost: Nat) (vertex: Position):
    (directions: List Direction) → (queue: Set (Nat, Position)) → (best: Table) → (Set (Nat, Position), Table)
  | [], queue, best => (queue, best)
  | [direction, ..rest], queue, best =>
    match edgeTo graph vertex direction with
      | None => relaxNear graph height width cost vertex rest queue best
      | Some (next, weight) =>
        if improves height width best next (cost + weight) then
          relaxNear graph height width cost vertex rest
            (queue.insert (cost + weight, next))
            (Table.set height width best next (cost + weight))
        else relaxNear graph height width cost vertex rest queue best

""" + k[b:]
write("dij-l3.sw", q)

r = k[:k.index("def relaxNear")] + """def onOption (found: Option a) (none: () → b) (some: a → b): b := match found with
  | None => none ()
  | Some value => some value

def relaxNear (graph: Graph) (height width cost: Nat) (vertex: Position):
    (directions: List Direction) → (queue: Set (Nat, Position)) → (best: Table) → (Set (Nat, Position), Table)
  | [], queue, best => (queue, best)
  | [direction, ..rest], queue, best =>
    onOption (vertex.step direction)
      (_ => relaxNear graph height width cost vertex rest queue best)
      (next => onOption (graph.stepCost next)
        (_ => relaxNear graph height width cost vertex rest queue best)
        (weight =>
          if improves height width best next (cost + weight) then
            relaxNear graph height width cost vertex rest
              (queue.insert (cost + weight, next))
              (Table.set height width best next (cost + weight))
          else relaxNear graph height width cost vertex rest queue best))

""" + k[k.index("def searchFrom "):]
write("dij-l4.sw", r)

s = d0[:d0.index("def FreeSpace.leftmostFit")] + """def fitting (length size: Nat) (starts: Set Nat): Option Span :=
  if length <= size then starts.min |> .map (start => ({ start, length = size }: Span)) else None

def restFit (length: Nat): (fuel: Nat) → (tree: Map.Tree Nat (Set Nat)) → (stack: List (Map.Tree Nat (Set Nat))) → (best: Span) → Span
  | Zero, _, _, best => best
  | Succ fuel, Bin size left key starts right, stack, best => restFit length fuel left [Bin size left key starts right, ..stack] best
  | Succ fuel, Tip, [Bin _ _ key starts right, ..stack], best =>
    match fitting length key starts with
      | None => restFit length fuel right stack best
      | Some span => restFit length fuel right stack (if span.start < best.start then span else best)
  | Succ fuel, Tip, _, best => best

def firstFit (length: Nat): (fuel: Nat) → (tree: Map.Tree Nat (Set Nat)) → (stack: List (Map.Tree Nat (Set Nat))) → Option Span
  | Zero, _, _ => None
  | Succ fuel, Bin size left key starts right, stack => firstFit length fuel left [Bin size left key starts right, ..stack]
  | Succ fuel, Tip, [Bin _ _ key starts right, ..stack] =>
    match fitting length key starts with
      | None => firstFit length fuel right stack
      | Some span => Some (restFit length fuel right stack span)
  | Succ fuel, Tip, _ => None

def FreeSpace.leftmostFit (free: FreeSpace) (length before: Nat): Option Span :=
  Quot.lift (raw => firstFit length 1000000 raw.tree []) (a b same => ?) free.raw |> .filter (.start < before)

""" + d0[d0.index("def FreeSpace.moveFile"):]
write("disk-l3.sw", once(s, "import Std.Parse", "import Std.Map.Tree (Bin, Tip)\nimport Std.Parse"))
