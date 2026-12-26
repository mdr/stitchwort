-- expect-error: E-EXTENSION-CLASH
-- A local method can't take a name that an enumeration has by itself, and the
-- error says that it does.
namespace Example

type Taking = | Owed | Asked | Paid

def later (taking: Taking): Taking :=
  def Taking.after (taking: Taking): Taking := Paid
  taking.after
