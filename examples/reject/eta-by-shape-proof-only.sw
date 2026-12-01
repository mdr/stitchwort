-- expect-error: E-REFL
-- A type whose only field is a proof has no eta (D1981): with it, any two
-- values would be equal through their proofs.
type Checked = | MkChecked (ok: 1 = 1)

theorem checkedEta ∀ (c: Checked): c = MkChecked c.ok := byComputing
