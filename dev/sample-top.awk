#!/usr/bin/awk -f
# Top functions by self samples in a macOS `sample` report file, with their
# biggest callers. Reads only the Call graph: section; a frame's name is the
# text after its sample count up to " (in ". Self samples are its count
# minus its children's counts. Inclusive totals and caller edges count each
# sample once per function or edge even when a recursive frame repeats on the
# path. Usage: awk -f dev/sample-top.awk REPORT.

function trim(s) {
    sub(/^[ \t]+/, "", s)
    sub(/[ \t]+$/, "", s)
    return s
}

function better(a, b) {
    if (self[a] != self[b]) return self[a] > self[b]
    if (total[a] != total[b]) return total[a] > total[b]
    return a < b
}

function finalize(i, parent, selfn, pname, key, j, dup, acaller) {
    if (!is_fn[i]) return
    selfn = count[i] - childsum[i]
    if (selfn < 0) selfn = 0
    self[name[i]] += selfn

    # Count the frame's inclusive samples only at the outermost occurrence of
    # its function on this path.
    dup = 0
    for (j = 1; j < i; j++)
        if (is_fn[j] && name[j] == name[i]) {
            dup = 1
            break
        }
    if (!dup) total[name[i]] += count[i]

    if (parent > 0 && is_fn[parent])
        pname = name[parent]
    else
        pname = "(thread)"

    # Likewise count a caller->callee edge only at its outermost occurrence.
    dup = 0
    for (j = 1; j < i; j++) {
        if (!is_fn[j]) continue
        if (j > 1 && is_fn[j - 1])
            acaller = name[j - 1]
        else
            acaller = "(thread)"
        if (acaller == pname && name[j] == name[i]) {
            dup = 1
            break
        }
    }
    if (!dup) {
        key = name[i] SUBSEP pname
        callers[key] += count[i]
        if (!(key in seen_caller)) {
            seen_caller[key] = 1
            caller_keys[++ncaller_keys] = key
        }
    }
}

function pop_until(d) {
    while (sp > 0 && depth[sp] >= d) {
        finalize(sp, sp > 1 ? sp - 1 : 0)
        sp--
    }
}

BEGIN {
    if (ARGC != 2) {
        print "usage: dev/sample-top.awk REPORT" > "/dev/stderr"
        exit 2
    }
    in_graph = 0
    base = -1
    sp = 0
    ncaller_keys = 0
    total_samples = 0
}

/^Call graph:[ \t]*$/ {
    in_graph = 1
    next
}

in_graph && /^[ \t]*$/ { in_graph = 0 }

in_graph {
    line = $0
    if (!match(line, /[0-9]+/)) next
    col = RSTART - 1                 # zero-based column of the count
    if (base < 0) base = col
    d = (col - base) / 2
    if (d < 0) d = 0
    d = int(d)

    cnt = substr(line, RSTART, RLENGTH)
    rest = substr(line, RSTART + RLENGTH + 1)
    at = index(rest, " (in ")
    fn = 0
    if (at > 0) {
        fn = 1
        nm = trim(substr(rest, 1, at - 1))
    } else {
        nm = trim(rest)
    }

    pop_until(d)

    if (d == 0) total_samples += cnt

    # A child at the next level contributes its count to the frame above it.
    if (sp > 0) childsum[sp] += cnt

    sp++
    depth[sp] = d
    count[sp] = cnt
    name[sp] = nm
    is_fn[sp] = fn
    childsum[sp] = 0
}

END {
    pop_until(-1)

    nfunc = 0
    for (f in self)
        if (self[f] > 0) keys[++nfunc] = f

    printf "total samples: %d\n", total_samples
    printf "%8s %8s  %s\n", "self", "total", "function"
    limit = nfunc < 25 ? nfunc : 25
    for (rank = 1; rank <= limit; rank++) {
        best = rank
        for (i = rank + 1; i <= nfunc; i++)
            if (better(keys[i], keys[best])) best = i
        tmp = keys[rank]; keys[rank] = keys[best]; keys[best] = tmp
        f = keys[rank]
        printf "%8d %8d  %s\n", self[f], total[f], f

        # The three biggest call edges into f.
        nc = 0
        for (i = 1; i <= ncaller_keys; i++) {
            key = caller_keys[i]
            cut = index(key, SUBSEP)
            if (substr(key, 1, cut - 1) == f)
                ckeys[++nc] = key
        }
        climit = nc < 3 ? nc : 3
        for (crank = 1; crank <= climit; crank++) {
            cbest = crank
            for (i = crank + 1; i <= nc; i++) {
                a = ckeys[i]; b = ckeys[cbest]
                if (callers[a] > callers[b] ||
                    (callers[a] == callers[b] && a < b))
                    cbest = i
            }
            tmp = ckeys[crank]; ckeys[crank] = ckeys[cbest]; ckeys[cbest] = tmp
            key = ckeys[crank]
            cut = index(key, SUBSEP)
            pname = substr(key, cut + 1)
            printf "%19s%s %d\n", "", "caller: " pname, callers[key]
        }
    }
}
