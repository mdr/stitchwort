-- expect-error: E-UNKNOWN-FIELD
-- `.total` on a `List Nat` looks in `List`, which has none. `Report.total`
-- takes the list and nothing else, so the suggested call ends there, with
-- no trailing `…` as if arguments were still to come. It is written as
-- this file would write it, `Report.total`, not `Tally.Report.total`.
namespace Tally

type Report = { title: Nat }

def Report.total (counts: List Nat): Nat := counts.foldLeft 0 (sum count => sum + count)

def grand (counts: List Nat): Nat := counts.total
