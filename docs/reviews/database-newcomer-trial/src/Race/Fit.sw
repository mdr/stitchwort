-- The tables fit the schema that the migrations make.
namespace Race
import Race.Schema (Schema)
import Std (byDecision)

theorem clubsFit: Clubs.table.faults Schema.current = [] := byDecision
theorem runnersFit: Runners.table.faults Schema.current = [] := byDecision
theorem finishesFit: Finishes.table.faults Schema.current = [] := byDecision
