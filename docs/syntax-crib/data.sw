namespace Probe

type Pt = { x: Nat, y: Nat }

type Wrap = | MkWrap (n: Nat)

def pair: Pair Nat Nat := (1, 2)

def a: Nat := pair.fst + pair.snd

def xs (c: Bool) (ys: List Nat): List Nat := [1, if c => 2, for y in ys => y, 3, ..ys]

theorem Pt.eta ∀ (p: Pt): { x = p.x, y = p.y } = p := byComputing

theorem pairEta ∀ (p: Pair Nat Nat): (p.fst, p.snd) = p := byComputing

theorem Wrap.eta ∀ (w: Wrap): MkWrap w.n = w := byComputing
