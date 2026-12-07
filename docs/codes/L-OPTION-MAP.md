# L-OPTION-MAP: A `match` on an `Option` that is `.map` or `.flatMap`

A hint: a `match` on an `Option` with `None => None` and `Some x => e`, with no guards and a plain variable, is `o.map (x => e')` when `e` is `Some e'`, and `o.flatMap (x => e)` otherwise. The library defines both methods by those alternatives. `lint --fix=option-map` writes the call; the two terms are convertible, so hashes may move through the edited declarations.
