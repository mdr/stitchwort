# L-MATCHES: A lambda that is `matches |`

A warning: a lambda that only matches on its parameters and whose last alternative is `_ => False` is `matches | p => c`, with the arms that return `True` written without `=> True`. `lint --fix=matches` writes it, which is the same term, so no hash moves.
