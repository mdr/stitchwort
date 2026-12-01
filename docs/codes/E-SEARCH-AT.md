# E-SEARCH-AT: A `search --at` that can't find its goal

`stitchwort search --at FILE:LINE` re-reads one goal out of a file and searches for what closes it. This error is the command's own: a `FILE:LINE` together with `--goal N` (give one or the other), a file it can't read or that doesn't load, a position with no goal, or a goal whose statement can't be written on its own to be searched. Point it at the line of a `?` (or pass `--goal` its number), in a file that checks or which the search can still read as it stands.
