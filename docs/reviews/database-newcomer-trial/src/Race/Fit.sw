-- The tables fit the schema that the migrations make.
namespace Race
import Race.Schema (Schema)
import Std (List, Sql, byDecision)

theorem clubsFit: Clubs.table.faults Schema.current = [] := byDecision
theorem runnersFit: Runners.table.faults Schema.current = [] := byDecision
theorem finishesFit: Finishes.table.faults Schema.current = [] := byDecision

--| The service's tables, which `Sql.overPostgres` compares with the
--| schema once more at the start.
def Tables.all: List Sql.Described := [Clubs.table.described, Runners.table.described, Finishes.table.described]
