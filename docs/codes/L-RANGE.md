# L-RANGE: A written `List.range` that is a range

A hint: a written `List.range a b` is the range `a ..< b`, and `List.range a (b + 1)` is `a ..= b`. The two are the same term, so `lint --fix=range` keeps every hash; it leaves alone a `List.range` as the right side of `in`, where `x in List.range a b` tests the list and `x in a ..< b` is the different `List.inRange`.
