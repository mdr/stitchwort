namespace Shop

import Shop.Schema (current)
import Shop.Schema.Table (rows)

type Shop = { jobs: List Nat }

test "the namespace beside a type of its name" := current == 1
test "a type inside that namespace" := rows { rows = 4 } == 4
