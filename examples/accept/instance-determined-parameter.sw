-- Instances whose later parameter a prerequisite fixes
-- (docs/proposals/multi-parameter-interfaces.md R3, SW-6054).

interface Items (c: Type) (item: Type) = { items: c → List item }

type Wrap (c: Type) = { inner: c }

instance Items.instList: Items (List a) a := { items = xs => xs }

-- `item` isn't in `Wrap c`: the instance found for `Items c` gives it.
instance Items.instWrap [auto inner: Items c item]: Items (Wrap c) item := { items = w => Items.items w.inner }

interface Origin (k: Type) = { origin: k }

instance Origin.instInt: Origin Int := { origin = 0 }

-- A scaling of `d` by `k`, over the origin of `k`.
interface Scaling (d k: Type) [auto origin: Origin k] = { scale: k → d → d }

instance Scaling.instInt: Scaling Int Int := { scale = p x => p * x }

-- A pair scales as its halves do: `k` and `origin` are fixed by the
-- instance found for `a`, and the one for `b` must agree.
instance Scaling.instPair [auto origin: Origin k] [auto first: Scaling a k] [auto second: Scaling b k]:
    Scaling (a, b) k :=
  { scale = p xy => (Scaling.scale p xy.fst, Scaling.scale p xy.snd) }

def count [auto i: Items c item] (xs: c): Nat := (Items.items xs).length

def triple [auto origin: Origin k] [auto scaling: Scaling d k] (p: k) (x: d): d :=
  Scaling.scale p (Scaling.scale p (Scaling.scale p x))

test "the item type comes from inside the wrapper" := count { inner = [1, 2, 3] } == 3
test "a pair scales by its halves' scalars" := Scaling.scale 3 ((1: Int), (2: Int)) == (3, 6)
test "nested pairs" := triple 2 (((1: Int), (2: Int)), (3: Int)) == ((8, 16), 24)
