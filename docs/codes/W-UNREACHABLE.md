# W-UNREACHABLE: An equation that can never match

A warning: an equation whose constructor can never match the indices there; it is dropped unchecked.

A `match` arm is warned about too when a hypothesis rules out every case it covers ("this case can't happen"), and the note says that it can be deleted. Where a later arm would then take its case, that arm is marked as well, and the two go together: the later one may be right only for the cases it has now, as `| _, never => never.impossible` is. Deleting every arm of the `match` that is warned about leaves one that checks. The function's `induct` then has no case for it (`examples/accept/induct-impossible-case-left-out.sw`).
