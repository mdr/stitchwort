-- expect-error: E-AUTO-STUCK
-- A check of a text, asked of a text with a variable in it (SW-7698): the
-- message names the variable, and leaves out what the check computed to.
namespace Probe
import Std (Text)

--| Whether `sql` is one statement: no `;` in it.
def fine (sql: Text): Bool := sql.all (char => char != ';')

type Statement = { text: Text }

def Statement.of (text: Text) [auto ok: fine text = True]: Statement := { text }

def spliced (postcode: Text): Statement := Statement.of "select * from parcels where postcode = '${postcode}'"
