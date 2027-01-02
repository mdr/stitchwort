--| Lemmas about subsequences ([`List.Subsequence`]), combinations
--| ([`List.combinations`]: their members and their number, the binomial
--| coefficient) and the count of `List.pairs` (n(n - 1)/2).

--| How many pairs `List.pairs` makes: n(n - 1)/2. One step of the count:
--| `x` is paired with the n others, and p is the number of pairs among those.
theorem List.pairsStep ∀ (n p: Nat) (h: p + p + n = n * n): (n + p) + (n + p) + Succ n = Succ n * Succ n := algebra [h]

--| Twice the number of pairs, and the number of elements, make n * n.
theorem List.lengthPairsDouble ∀ (xs: List a):
    List.length (List.pairs xs) + List.length (List.pairs xs) + List.length xs = List.length xs * List.length xs :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      rewrite List.lengthAppend (List.map xs (y => MkPair x y)) (List.pairs xs),
          List.lengthMap xs (y => MkPair x y) then
        List.pairsStep (List.length xs) (List.length (List.pairs xs)) (List.lengthPairsDouble xs)

theorem List.pairsDoubleSub ∀ (n p: Nat) (h: p + p + n = n * n): p + p = n * (n - 1) := match n with
  | Zero | Succ _ => algebra [h]

--| Twice the number of pairs is n * (n - 1).
theorem List.lengthPairsDoubled ∀ (xs: List a):
    List.length (List.pairs xs) + List.length (List.pairs xs) = List.length xs * (List.length xs - 1) :=
  List.pairsDoubleSub (List.length xs) (List.length (List.pairs xs)) (List.lengthPairsDouble xs)

--| n(n - 1)/2 pairs.
theorem List.lengthPairs ∀ (xs: List a): List.length (List.pairs xs) = List.length xs * (List.length xs - 1) / 2 :=
  rewrite Eq.flipped (List.lengthPairsDoubled xs), Nat.halfDouble (List.length (List.pairs xs))

--| At most n * n pairs: the bound a cost proof wants, without the
--| subtraction and halving of [`List.lengthPairs`].
theorem List.lengthPairsLe ∀ (xs: List a): xs.pairs.length ≤ xs.length * xs.length :=
  arithmetic [List.lengthPairsDouble xs]

--| Adding an element in front keeps every subsequence.
theorem List.subsequenceCons ∀ (x: a) (s ys: List a) (h: List.Subsequence s ys): List.Subsequence s [x, ..ys] :=
  match s with
    | [] => Trivial
    | [y, ..s] => Inr h

theorem List.subsequenceRefl ∀ (xs: List a): List.Subsequence xs xs := match xs with
  | [] => Trivial
  | [x, ..xs] => Inl (Both byComputing (List.subsequenceRefl xs))

theorem List.subsequenceLength ∀ (s ys: List a) (h1: List.Subsequence s ys): List.length s ≤ List.length ys :=
  match s, ys, h1 with
    | [], ys, h => byComputing
    | [x, ..xs], [], h => h.impossible
    | [x, ..xs], [y, ..ys], Inl (Both e h) => List.subsequenceLength xs ys h
    | [x, ..xs], [y, ..ys], Inr h =>
      Nat.leTrans
        (List.length [x, ..xs])
        (List.length ys)
        (Succ (List.length ys))
        (List.subsequenceLength [x, ..xs] ys h)
        (Nat.leSucc (List.length ys))

--| Dropping the first element keeps a subsequence.
theorem List.subsequenceTail ∀ (x: a) (s ys: List a) (h1: List.Subsequence [x, ..s] ys): List.Subsequence s ys :=
  match ys, h1 with
    | [], h => h.impossible
    | [y, ..ys], Inl (Both e h) => List.subsequenceCons y s ys h
    | [y, ..ys], Inr h => List.subsequenceCons y s ys (List.subsequenceTail x s ys h)

--| A subsequence of a subsequence is a subsequence.
theorem List.subsequenceTrans ∀ (xs ys zs: List a)
    (h: List.Subsequence xs ys)
    (h3: List.Subsequence ys zs):
    List.Subsequence xs zs :=
  match xs, ys, zs, h, h3 with
    | [], ys, zs, h1, h2 => Trivial
    | [x, ..xs], [], zs, h1, h2 => h1.impossible
    | [x, ..xs], [y, ..ys], [], h1, h2 => h2.impossible
    | [x, ..xs], [y, ..ys], [z, ..zs], h1, Inr h2 => Inr (List.subsequenceTrans [x, ..xs] [y, ..ys] zs h1 h2)
    | [x, ..xs], [y, ..ys], [z, ..zs], Inl (Both e1 h1), Inl (Both e2 h2) =>
      Inl (Both (Eq.trans e1 e2) (List.subsequenceTrans xs ys zs h1 h2))
    | [x, ..xs], [y, ..ys], [z, ..zs], Inr h1, Inl (Both e2 h2) => Inr (List.subsequenceTrans [x, ..xs] ys zs h1 h2)

--| Every subsequence of `xs` is one of its combinations of its own length.
theorem List.combinationsMemLength ∀ (xs ys: List a)
    (h1: List.Subsequence ys xs):
    ys ∈ List.combinations xs (List.length ys) :=
  match xs, ys, h1 with
    | [], [], h => Inl byComputing
    | [], [y, ..ys], h => h.impossible
    | [x, ..xs], [], h => Inl byComputing
    | [x, ..xs], [y, ..ys], Inl (Both e h) =>
      List.memAppendLeft
        [y, ..ys]
        (List.map (List.combinations xs (List.length ys)) (zs => [x, ..zs]))
        (List.combinations xs (Succ (List.length ys)))
        (rewrite e then
          List.memMapIntro (List.combinations xs (List.length ys)) ys (List.combinationsMemLength xs ys h) (zs =>
            [x, ..zs]))
    | [x, ..xs], [y, ..ys], Inr h =>
      List.memAppendRight
        [y, ..ys]
        (List.map (List.combinations xs (List.length ys)) (zs => [x, ..zs]))
        (List.combinations xs (Succ (List.length ys)))
        (List.combinationsMemLength xs [y, ..ys] h)

--| A subsequence of `xs` of length `k` is one of its combinations of `k`.
theorem List.memCombinationsIntro ∀ (xs ys: List a) (k: Nat)
    (sub: List.Subsequence ys xs)
    (len: List.length ys = k):
    ys ∈ List.combinations xs k :=
  rewrite <- len then List.combinationsMemLength xs ys sub

--| A combination of `k` elements of `xs` has `k` elements and is a subsequence of `xs`.
theorem List.memCombinationsElim ∀ (xs: List a) (k: Nat) (ys: List a)
    (h: ys ∈ List.combinations xs k):
    (List.length ys = k) ∧ (List.Subsequence ys xs) :=
  match xs, k, h with
    | xs, Zero, Inl e => rewrite <- e then Both byComputing Trivial
    | xs, Zero, Inr m => m.impossible
    | [], Succ k, m => m.impossible
    | [x, ..xs], Succ k, m =>
      match List.memAppendElim ys
        (List.map (List.combinations xs k) (zs => [x, ..zs]))
        (List.combinations xs (Succ k))
        m with
        | Inl inMap => Exists.elim (List.memMapElim (zs => [x, ..zs]) ys (List.combinations xs k) inMap) (zs both =>
          match List.memCombinationsElim xs k zs both.left with
            | Both len sub => rewrite <- And.right both then Both (Eq.cong Succ len) (Inl (Both byComputing sub)))
        | Inr inRest =>
          match List.memCombinationsElim xs (Succ k) ys inRest with
            | Both len sub => Both len (List.subsequenceCons x ys xs sub)

--| The choices of `k` from `xs` are the subsequences of `xs` of length `k`:
--| [`List.memCombinationsElim`] and [`List.memCombinationsIntro`] as one
--| statement.
theorem List.memCombinations ∀ [xs: List a] [k: Nat] [ys: List a]:
    ys ∈ List.combinations xs k ↔ List.length ys = k ∧ List.Subsequence ys xs :=
  {
    forward = member => List.memCombinationsElim xs k ys member,
    backward = both => List.memCombinationsIntro xs ys k both.right both.left
  }

--| Taking apart a choice from `Cons x rest`: it starts with `x` and continues with a choice
--| from `rest` of one fewer, or it is a choice from `rest`. (Each way round.)
theorem List.memCombinationsCons ∀ (y: a) (zs: List a) (x: a) (rest: List a) (k: Nat):
    ([y, ..zs] ∈ List.combinations [x, ..rest] (Succ k))
      ↔ (((y = x) ∧ (zs ∈ List.combinations rest k)) ∨ ([y, ..zs] ∈ List.combinations rest (Succ k))) :=
  {
    forward = m =>
      match List.memAppendElim
        [y, ..zs]
        (List.map (List.combinations rest k) (ws => [x, ..ws]))
        (List.combinations rest (Succ k))
        m with
        | Inl inMap =>
          Exists.elim (List.memMapElim (ws => [x, ..ws]) [y, ..zs] (List.combinations rest k) inMap) (ws both =>
            let made := both.right
            let headIs: x = y := Option.someInjective (Eq.cong List.head made)
            let tailIs: ws = zs := Eq.cong (.drop 1) made
            Inl (Both headIs.flipped (rewrite <- tailIs then And.left both)))
        | Inr inRest => Inr inRest,
    backward = match
      | Inl both =>
        List.memAppendLeft
          [y, ..zs]
          (List.map (List.combinations rest k) (ws => [x, ..ws]))
          (List.combinations rest (Succ k))
          (rewrite And.left both then List.memMapIntro (List.combinations rest k) zs both.right (ws => [x, ..ws]))
      | Inr inRest =>
        List.memAppendRight
          [y, ..zs]
          (List.map (List.combinations rest k) (ws => [x, ..ws]))
          (List.combinations rest (Succ k))
          inRest
  }

--| The choices of one element are the elements.
theorem List.memCombinationsOne ∀ (v: a) (xs: List a): ([v] ∈ List.combinations xs 1) ↔ (v ∈ xs) := match xs with
  | [] => { forward = m => m, backward = m => m }
  | [x, ..rest] => {
    forward = m =>
      match (List.memCombinationsCons v [] x rest 0).forward m with
        | Inl both => Inl both.left.flipped
        | Inr later => Inr ((List.memCombinationsOne v rest).forward later),
    backward = m =>
      (List.memCombinationsCons v [] x rest 0).backward
        (match m with
          | Inl e => Inl (Both e.flipped (Inl byComputing))
          | Inr later => Inr ((List.memCombinationsOne v rest).backward later))
  }

--| The choices of two elements are the pairs.
theorem List.memCombinationsTwo ∀ (u v: a) (xs: List a): ([u, v] ∈ List.combinations xs 2) ↔ ((u, v) ∈ List.pairs xs) :=
  match xs with
    | [] => { forward = m => m, backward = m => m }
    | [x, ..rest] => {
      forward = m =>
        (List.memPairsCons u v x rest).backward
          (match (List.memCombinationsCons u [v] x rest 1).forward m with
            | Inl both => Inl (Both both.left ((List.memCombinationsOne v rest).forward both.right))
            | Inr later => Inr ((List.memCombinationsTwo u v rest).forward later)),
      backward = m =>
        (List.memCombinationsCons u [v] x rest 1).backward
          (match (List.memPairsCons u v x rest).forward m with
            | Inl both => Inl (Both both.left ((List.memCombinationsOne v rest).backward both.right))
            | Inr later => Inr ((List.memCombinationsTwo u v rest).backward later))
    }

--| The count of combinations, one element at a time (Pascal's rule): those with the first element, and those without.
theorem List.lengthCombinationsCons ∀ (x: a) (xs: List a) (k: Nat):
    List.length (List.combinations [x, ..xs] (Succ k))
      = List.length (List.combinations xs k) + List.length (List.combinations xs (Succ k)) :=
  rewrite List.lengthAppend (List.map (List.combinations xs k) (zs => [x, ..zs])) (List.combinations xs (Succ k)),
      List.lengthMap (List.combinations xs k) (zs => [x, ..zs])

--| The number of `k`-element choices is the binomial coefficient: by induction
--| on `xs` and `k`, where the cons case splits the choices by whether they
--| take the head with [`List.lengthCombinationsCons`].
theorem List.lengthCombinations ∀ (xs: List a) (k: Nat):
    List.length (List.combinations xs k) = Nat.choose (List.length xs) k :=
  match k with
    | Zero => byComputing
    | Succ k =>
      match xs with
        | [] => byComputing
        | [x, ..xs] =>
          rewrite List.lengthCombinationsCons x xs k, List.lengthCombinations xs k, List.lengthCombinations xs (Succ k)
