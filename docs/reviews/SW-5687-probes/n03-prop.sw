type Claim = new (0 = 1)
theorem same ∀ (a b: Claim): a = b := byComputing
type Fine = new (0 = 0)
theorem same2 ∀ (a b: Fine): a = b := byComputing
