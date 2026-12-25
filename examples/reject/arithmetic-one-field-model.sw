-- expect-error: E-ARITHMETIC
-- An `arithmetic` that fails with the types of one number read says so of the
-- numbers: its facts and its model are of `due.days`, not of comparisons
-- (SW-8311).

import Std (Date)

theorem wrongWay ∀ (due today later: Date) (h: due ≤ today) (k: today < later): later ≤ due := arithmetic
