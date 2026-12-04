-- expect-error: E-ALGEBRA
-- `Bool` has no `CommutativeRing` instance, so `algebra` can't work in it;
-- the message names the interface.

theorem orSelf ∀ (a: Bool): a = a := algebra
