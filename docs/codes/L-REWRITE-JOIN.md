# L-REWRITE-JOIN: Two `rewrite` steps that are one

A warning: `rewrite a then rewrite b` is the single step `rewrite a, b`. `lint --fix=rewrite-join` joins them, which is the same term, so no hash moves.
