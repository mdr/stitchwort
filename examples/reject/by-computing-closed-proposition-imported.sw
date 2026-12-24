-- expect-error: E-TYPE-MISMATCH
-- The note that points from `byComputing` to `byDecision` leaves the import
-- out where the file already has it.
import Std (byDecision)

theorem late: 480 < 1080 ∧ 1080 ≤ 1440 := byDecision

theorem early: 480 < 1080 ∧ 1080 ≤ 1440 := byComputing
