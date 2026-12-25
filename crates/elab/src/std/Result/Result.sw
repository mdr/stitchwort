--| Functions on `Result` (the type and `Result.getOrElse` are in the core,
--| `core/Result.sw`). `Std.Fail` turns a failing computation into a `Result`
--| and back.
--| `map`, `mapError`, `flatMap` and `traverse` take a function that may
--| perform abilities, which they perform, as `List.map` does.
-- (docs/proposals/errors.md §3.2)

--| `f` of the value; an error stays as it is.
def Result.map: (result: Result a err) → (f: a → {e} b) → {e} Result b err
  | Ok x, f => Ok (f x)
  | Err m, _ => Err m

--| Mapping with functions that agree everywhere gives the same result.
-- Here, beside `Result.map`: `rewrite` and `decreasing` look it up by name
-- wherever `Result.map` is loaded (crates/elab/src/congruence.rs). Its
-- shape is `List.mapCong`'s.
theorem Result.mapCong ∀ (x: Result a err) (f1 f2: a → b)
    (ef: ∀ (y: a) => f1 y = f2 y):
    Result.map x f1 = Result.map x f2 :=
  match x with
    | Ok y => Eq.cong Ok (ef y)
    | Err _ => byComputing

--| `f` of the error; a value stays as it is.
def Result.mapError: (result: Result a err) → (f: err → {e} d) → {e} Result a d
  | Ok x, _ => Ok x
  | Err m, f => Err (f m)

--| Mapping the error with functions that agree everywhere gives the same result.
-- Here, beside `Result.mapError`: `rewrite` and `decreasing` look it up by
-- name wherever `Result.mapError` is loaded (crates/elab/src/congruence.rs).
theorem Result.mapErrorCong ∀ (x: Result a err) (f1 f2: err → d)
    (ef: ∀ (m: err) => f1 m = f2 m):
    Result.mapError x f1 = Result.mapError x f2 :=
  match x with
    | Ok _ => byComputing
    | Err m => Eq.cong Err (ef m)

--| `f` of the value, which may itself fail; an error stays as it is.
def Result.flatMap: (result: Result a err) → (f: a → {e} Result b err) → {e} Result b err
  | Ok x, f => f x
  | Err m, _ => Err m

--| Flat-mapping with functions that agree everywhere gives the same result.
-- Here, beside `Result.flatMap`: `rewrite` and `decreasing` look it up by
-- name wherever `Result.flatMap` is loaded (crates/elab/src/congruence.rs).
-- Its shape is `List.flatMapCong`'s.
theorem Result.flatMapCong ∀ (x: Result a err) (f1 f2: a → Result b err)
    (ef: ∀ (y: a) => f1 y = f2 y):
    Result.flatMap x f1 = Result.flatMap x f2 :=
  match x with
    | Ok y => ef y
    | Err _ => byComputing

--| `Some` of the value, or `None` for an error (which is dropped).
def Result.toOption: (result: Result a e) → Option a
  | Ok x => Some x
  | Err _ => None

--| Whether there is a value: `(Ok 3).isOk` is `True`.
def Result.isOk: (result: Result a e) → Bool
  | Ok _ => True
  | Err _ => False

--| Whether there is an error: `(Err "no").isErr` is `True`; it is the
--| opposite of [`Result.isOk`].
def Result.isErr: (result: Result a e) → Bool
  | Ok _ => False
  | Err _ => True

--| `isErr` is the opposite of `isOk`.
theorem Result.isErrNotOk ∀ (r: Result a e): r.isErr = !r.isOk := match r with | Ok _ | Err _ => byComputing

--| `f` of each element in turn: every value, or the first error. A loop, so
--| it is stack-safe on long lists; [`Result.traverseCons`] is its step.
def Result.traverse (xs: List a) (f: a → {e} Result b err): {e} Result (List b) err := Result.traverseLoop f [] xs

--| The loop of `Result.traverse`: `done` holds the values so far, last first.
--| It stops at the first error.
@[tailrec]
def Result.traverseLoop (f: a → {e} Result b err) (done: List b): (xs: List a) → {e} Result (List b) err
  | [] => Ok (List.reverseOnto done [])
  | [x, ..xs] =>
    match f x with
      | Ok y => Result.traverseLoop f [y, ..done] xs
      | Err m => Err m

--| The loop of `Result.traverse` with functions that agree everywhere gives the same result.
-- Here, beside `Result.traverseLoop`, so that `Result.traverseCong` follows.
theorem Result.traverseLoopCong ∀ (f1 f2: a → Result b err) (done: List b) (xs: List a)
    (ef: ∀ (y: a) => f1 y = f2 y):
    Result.traverseLoop f1 done xs = Result.traverseLoop f2 done xs :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      rewrite ef x then
        match f2 x with
          | Ok y => Result.traverseLoopCong f1 f2 [y, ..done] xs ef
          | Err m => byComputing

--| `Result.traverse` with functions that agree everywhere gives the same result.
-- Here, beside `Result.traverse`: `rewrite` and `decreasing` look it up by
-- name wherever `Result.traverse` is loaded (crates/elab/src/congruence.rs).
theorem Result.traverseCong ∀ (xs: List a) (f1 f2: a → Result b err)
    (ef: ∀ (y: a) => f1 y = f2 y):
    Result.traverse xs f1 = Result.traverse xs f2 :=
  Result.traverseLoopCong f1 f2 [] xs ef

--| Two maps are one map of the composite.
theorem Result.mapMap ∀ (f: a → b) (g: b → c) (r: Result a e):
    Result.map (Result.map r f) g = Result.map r (x => g (f x)) :=
  match r with | Ok _ | Err _ => byComputing

theorem Result.okInjective ∀ [x y: a] (h: (Ok x: Result a e) = Ok y): x = y := Eq.cong (.getOrElse x) h

--| Two refusals that are equal have equal errors.
theorem Result.errInjective ∀ [x y: e] (h: (Err x: Result a e) = Err y): x = y :=
  Eq.cong
    (match
      | Ok _ => x
      | Err error => error)
    h

--| If `flatMap f r` is `Ok v`, then `r` held some `u` with `f u = Ok v`.
theorem Result.flatMapEqOk [goal: Prop]:
    ∀ (r: Result a e) (f: a → Result b e) (v: b) => Result.flatMap r f = Ok v
      → ∀ (cont: ∀ (u: a) => r = Ok u → f u = Ok v → goal) => goal
  | Ok u, f, v, h, use => use u byComputing h
  | Err m, f, v, h, use => (Result.errNotOk h).impossible

--| The values done so far go in front of what the rest gives.
theorem Result.traverseLoopDone ∀ (f: a → Result b e) (xs: List a) (done: List b):
    Result.traverseLoop f done xs = Result.map (Result.traverseLoop f [] xs) (ys => List.reverseOnto done ys) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      match e: f x with
        | Ok y =>
          rewrite Result.traverseLoopDone f xs [y, ..done],
              Result.traverseLoopDone f xs [y],
              Result.mapMap
                (ys => List.reverseOnto [y] ys)
                (ys => List.reverseOnto done ys)
                (Result.traverseLoop f [] xs)
        | Err m => byComputing

--| The step of `Result.traverse`, which the loop form hides.
theorem Result.traverseCons ∀ (f: a → Result b e) (x: a) (xs: List a):
    Result.traverse [x, ..xs] f = Result.flatMap (f x) (y => Result.map (Result.traverse xs f) (Cons y)) :=
  match e: f x with
    | Ok y => rewrite Result.traverseLoopDone f xs [y]
    | Err m => byComputing

--| A `traverse` that failed failed at one of its elements: some element `f`
--| gives an error for. Proof idea: by induction, splitting on the first
--| element's `f`; if it is `Ok`, `Result.traverseCons` makes the rest fail.
theorem Result.traverseErr ∀ (f: a → Result b e) (xs: List a) (error: e)
    (failed: Result.traverse xs f = Err error):
    ∃ (x ∈ xs) => ∃ (other: e) => f x = Err other :=
  match xs with
    | [x, ..rest] =>
      let stepped := Eq.trans (Result.traverseCons f x rest).flipped failed
      match first: f x with
        | Err other => (x, Inl byComputing, Witness other first)
        | Ok y =>
          let failed2: Result.map (Result.traverse rest f) (Cons y) = Err error := stepped
          match later: Result.traverse rest f with
            | Err m =>
              let (z, member, found) := Result.traverseErr f rest m later
              (z, Inr member, found)

--| A `traverse` that gave `Ok ys`: each value is what `f` gave for its input,
--| so whatever `r` each `Ok` of `f` satisfies holds pairwise.
theorem Result.traverseAll2 ∀ (f: a → Result b e) (r: a → b → Prop) (each: ∀ (x: a) (y: b) => f x = Ok y → r x y)
    (xs: List a) (ys: List b)
    (done: Result.traverse xs f = Ok ys):
    List.All2 r xs ys :=
  match xs with
    | [] => rewrite <- Result.okInjective done then Trivial
    | [x, ..rest] =>
      Result.flatMapEqOk
        (f x)
        (y => Result.map (Result.traverse rest f) (Cons y))
        ys
        (rewrite Result.traverseCons f x rest at done then done)
        (y first later =>
          match e: Result.traverse rest f with
            | Ok zs =>
              rewrite <- Result.okInjective later then Both (each x y first) (Result.traverseAll2 f r each rest zs e))

--| The converse of [`Result.traverseAll2`]: if `f` gives `Ok y` for every
--| pair that `r` relates, then `traverse` over lists `r` relates pairwise
--| gives `Ok` of the second list.
theorem Result.traverseOfAll2 ∀ (f: a → Result b e) (r: a → b → Prop)
    (each: ∀ (x: a) (y: b) => r x y → f x = Ok y)
    (xs: List a) (ys: List b)
    (all: List.All2 r xs ys):
    Result.traverse xs f = Ok ys :=
  match xs, ys with
    | [], [] => byComputing
    | [x, ..rest], [y, ..more] =>
      rewrite Result.traverseCons f x rest, each x y all.left, Result.traverseOfAll2 f r each rest more all.right

--| The value in an `Option`, or `Err err`: `t.toNat.toResult "not a number"`.
def Option.toResult: (option: Option a) → (err: e) → Result a e
  | None, err => Err err
  | Some x, _ => Ok x

theorem Result.toOptionToResult ∀ (err: e) (o: Option a): Result.toOption (Option.toResult o err) = o := match o with
  | None | Some _ => byComputing

test "Result of ()" := (Ok (): Result () Text) == Ok () ∧ (Err "no": Result () Text) != Ok ()
test "Result.isErr" := (Err "no": Result Nat Text).isErr ∧ ¬(Ok 2: Result Nat Text).isErr
test "Result.map" := Result.map (Ok 2: Result Nat Text) (+ 1) == Ok 3
test "Result.map, an error" := Result.map (Err "no": Result Nat Text) (+ 1) == Err "no"
test "Result.mapError" := Result.mapError (Err "no": Result Nat Text) (m => Text.append m "!") == Err "no!"
test "Result.flatMap" := Result.flatMap (Ok 0: Result Nat Text) (n => if n > 0 then Ok n else Err "zero") == Err "zero"
test "Result.traverse" :=
  Result.traverse [1, 2, 3] (n => if n > 0 then Ok n else Err "zero") == (Ok [1, 2, 3]: Result (List Nat) Text)
test "Result.traverse stops at the first error" :=
  Result.traverse [2, 1, 0] (n => if n > 1 then Ok n else Err (Nat.toText n)) == (Err "1": Result (List Nat) Text)
test "Option.toResult" :=
  Option.toResult (None: Option Nat) "none" == Err "none" ∧ Option.toResult (Some 1) "none" == (Ok 1: Result Nat Text)
