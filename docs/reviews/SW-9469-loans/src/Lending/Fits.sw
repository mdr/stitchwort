--| The tables of the program are those of the database.
namespace Lending.Fits
import Lending.Model (Tables)
import Lending.Schema (Schema)
import Std (byDecision)

theorem tablesFit: Schema.current.faults Tables.all = [] := byDecision
