--| Lemmas about sliding windows (`List.windows`): how many there are, how
--| long each is, one step at a time, and the same as the suffixes cut to
--| `size`, keeping the whole ones. A file of its own: they use `arithmetic`
--| and `List.filter`, which a program using only `take` and `drop`
--| (`List/Take.sw`) shouldn't check.

theorem List.lengthWindowsCount ∀ (size count: Nat) (xs: List a):
    List.length (List.windowsCount size count xs) = count :=
  match count with
    | Zero => byComputing
    | Succ count => Eq.cong Succ (List.lengthWindowsCount size count (List.drop xs 1))

--| A list of length n has n + 1 - size windows.
theorem List.lengthWindows ∀ (xs: List a) (size: Nat): List.length (List.windows xs size) = List.length xs + 1 - size :=
  List.lengthWindowsCount size (List.length xs + 1 - size) xs

theorem List.lengthOfMemWindowsCount ∀ (size: Nat):
    ∀ (count: Nat) (xs: List a) => count ≤ List.length xs + 1 - size
      → ∀ (w ∈ List.windowsCount size count xs) => List.length w = size
  | Zero, xs, h, w, m => m.impossible
  | Succ count, [], h, w, Inl e => Eq.trans (Eq.cong List.length e.flipped) (List.lengthTake [] size (arithmetic))
  | Succ count, [], h, w, Inr m => List.lengthOfMemWindowsCount size count [] (arithmetic) w m
  | Succ count, [x, ..rest], h, w, Inl e =>
    Eq.trans (Eq.cong List.length e.flipped) (List.lengthTake [x, ..rest] size (arithmetic))
  | Succ count, [x, ..rest], h, w, Inr m => List.lengthOfMemWindowsCount size count rest (arithmetic) w m

--| Every window of `List.windows xs size` has `size` elements.
theorem List.lengthOfMemWindows ∀ (xs: List a) (size: Nat) (w: List a)
    (m: w ∈ List.windows xs size):
    List.length w = size :=
  List.lengthOfMemWindowsCount size (List.length xs + 1 - size) xs (Nat.leRefl (List.length xs + 1 - size)) w m

--| A list with a whole window at its start: that window, then the windows of
--| the rest.
theorem List.windowsCons ∀ (x: a) (rest: List a) (size: Nat)
    (h: size ≤ List.length [x, ..rest]):
    List.windows [x, ..rest] size = [List.take [x, ..rest] size, ..List.windows rest size] :=
  Eq.cong
    (count => List.windowsCount size count [x, ..rest])
    (arithmetic: List.length [x, ..rest] + 1 - size = Succ (List.length rest + 1 - size))

--| A list shorter than a window has none.
theorem List.windowsShort ∀ (xs: List a) (size: Nat) (h: List.length xs < size): List.windows xs size = [] :=
  Eq.cong (count => List.windowsCount size count xs) (arithmetic: List.length xs + 1 - size = 0)

--| The windows are the suffixes cut to `size`, keeping those that are whole.
theorem List.windowsTails ∀ (xs: List a) (size: Nat):
    List.windows xs size = List.filter (List.map (List.tails xs) (.take size)) (window => window.length == size) :=
  match xs, size with
    | [], Zero => byComputing
    | [], Succ size => List.windowsShort [] (Succ size) byComputing
    | [x, ..rest], size =>
      if h: size ≤ List.length [x, ..rest] then
        calc List.windows [x, ..rest] size
          _ = [List.take [x, ..rest] size, ..List.windows rest size] := List.windowsCons x rest size h
          _ = [List.take [x, ..rest] size, ..List.filter (List.map (List.tails rest) (.take size)) (.length == size)] :=
            Eq.cong (Cons (List.take [x, ..rest] size)) (List.windowsTails rest size)
          _ = List.filter (List.map (List.tails [x, ..rest]) (.take size)) (.length == size) :=
            Eq.flipped (List.filterKeep _ _ _ (rewrite List.lengthTake [x, ..rest] size h then DecEq.refl size))
      else
        calc List.windows [x, ..rest] size
          _ = [] := List.windowsShort [x, ..rest] size (arithmetic)
          _ = List.windows rest size := Eq.flipped (List.windowsShort rest size (arithmetic))
          _ = List.filter (List.map (List.tails rest) (.take size)) (.length == size) := List.windowsTails rest size
          _ = List.filter (List.map (List.tails [x, ..rest]) (.take size)) (.length == size) :=
            Eq.flipped
              (List.filterSkip
                (List.map (List.tails rest) (.take size))
                (.length == size)
                (List.take [x, ..rest] size)
                (rewrite List.takeAll [x, ..rest] size (arithmetic) then Decidable.toBoolOfNot _ (same => arithmetic)))

theorem List.windowsExample: List.windows [1, 2, 3, 4] 3 = [[1, 2, 3], [2, 3, 4]] := byComputing
