-- metrics: retry retype_total: fired
-- metrics: retry retype_total: rescued
-- A definition whose body keeps a callback in a data type, where only total
-- code can go, fails with its row variable `e` open; it is checked again
-- with `e` total (D1215), and then it is accepted, taking only total
-- callbacks. The retry is `retype_total` in `STITCHWORT_RETRY_METRICS`
-- (SW-6299, after `partial-row-total-body.sw`, which rejects a partial
-- callback for it).

import Std (Fail)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def viaJob (f: () → {Fail | e} Nat): {e} Nat := runJob (MkJob f)

test "a total callback" := viaJob (() => 4) == 4
