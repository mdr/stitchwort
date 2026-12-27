-- `import Std (Sql)` brings the ability's operations, `ask` among them, and an
-- import by name comes before an `import … (..)`: the message says so.
namespace Shop

import Std (Sql)
import Prices (..)

def total (count: Nat): Nat := ask 3 count
