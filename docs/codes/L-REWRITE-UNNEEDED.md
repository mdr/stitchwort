# L-REWRITE-UNNEEDED: A `rewrite` step that does nothing

A warning: a `rewrite` step whose guard is already refined by the goal leaves the goal as it was, so the step can be dropped. `lint --fix=rewrite-unneeded` removes it; the statement is unchanged.
