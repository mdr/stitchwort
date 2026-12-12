type Closing (shapes: Map Position Shape) (start at: Position) (leaving: Direction) (unvisited rest: Set Position)
    (closer: Direction) (startsAs: Shape): Prop = {
  found: shapes.get start = Some startsAs
}

type Synonym (shapes: Map Position Shape) (start at: Position) (leaving: Direction)
    (unvisited rest: Set Position) (closer: Direction) = Nat

type Short (a: Nat) (b: Set Nat): Prop = { fits: a = a }
