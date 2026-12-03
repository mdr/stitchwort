type Wrapper = | Wrap (inner: Nat)
type Two = | MkTwo (l: Wrapper) (r: Wrapper)
theorem bad: ∀ (t: Two) => t = MkTwo (Wrap t.r.inner) t.l → Void
  | t, ()

theorem boom: Void := bad (MkTwo (Wrap 1) (Wrap 1)) byComputing
