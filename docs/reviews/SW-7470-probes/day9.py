#!/usr/bin/env python3
"""day9.py KIND > out.sw: 2024 day 9's program itself (not the plain twin) with
one change. KIND: same (none), unshared (a set of starts is taken out of the
map before it is changed, so its cells are reused), fold (the search folds
over the map, with no list of its entries), both. (SW-7470)"""
import sys
from pathlib import Path
s = (Path(__file__).parents[3] / "aoc/src/Aoc/Year2024/Day09/Day09.sw").read_text()
def change(old, new):
    global s
    assert s.count(old) == 1, old
    s = s.replace(old, new)
change("namespace Aoc.Year2024.Day09\n", "")
if sys.argv[1] in ("unshared", "both"):
    change("free else free.insertIn span.length span.start\n", """free
  else
    let starts := free.getOr span.length Set.empty
    (free.insert span.length Set.empty).insert span.length (starts.insert span.start)
""")
    change("FreeSpace := free.removeIn span.length span.start\n", """FreeSpace :=
  let starts := free.getOr span.length Set.empty
  let left := (free.insert span.length Set.empty, starts.remove span.start)
  if left.snd.isEmpty then left.fst.remove span.length else left.fst.insert span.length left.snd
""")
if sys.argv[1] in ("fold", "both"):
    a, b = s.index("  free.toList\n"), s.index("    |> .filter (.start < before)")
    s = s[:a] + """  free.foldLeft (None: Option Span) (best spanLength starts =>
    if length <= spanLength then
      match starts.min with
        | None => best
        | Some start => match best with
          | None => Some { start, length = spanLength }
          | Some current => if start < current.start then Some { start, length = spanLength } else best
    else best)
""" + s[b:]
print(s, end="")
