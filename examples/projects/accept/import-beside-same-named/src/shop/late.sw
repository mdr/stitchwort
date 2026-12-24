namespace Shop.Late

import Std (Nat)
import Shop (Shop)
import Shop.Schema (..)

def count (shop: Shop): Nat := shop.jobs.length + current

test "beside an imported type" := count { jobs = [] } == 1
