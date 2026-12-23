-- The shapes of the three real examples in the paper, written the shorter
-- way that already checks.

-- aoc 2021 day 15, `tiledLevelAt`: three nested ifs as one chain.
def tiled (height width row column: Nat): Option Nat :=
  if height != 0 && width != 0 && row < 5 * height && column < 5 * width then
    Some (row % height + column % width + row / height + column / width)
  else None

type Space = {
  width: Nat,
  height: Nat,
  widthPositive: width ≠ 0,
  heightPositive: height ≠ 0
}

-- aoc 2024 day 14, `Space.fromArgs`: two named ifs as one named `&&`,
-- whose sides don't need each other.
def space (width height: Nat): Option Space :=
  if positive: width ≠ 0 && height ≠ 0 then
    Some { width, height, widthPositive = positive.left, heightPositive = positive.right }
  else None
