#!/usr/bin/env python3
"""Inclusive/self time tree of one thread of a macOS `sample` report (SW-7354).

usage: python3 -I dev/profile_tree.py REPORT [--thread N|busiest] [--under FRAME]
                                      [--depth N] [--min PERCENT]

REPORT is the file `sample <pid> N -file REPORT` writes (demangle it first
with `c++filt -n`, as `task profile:check` does). Frames are merged by name
along the path from the thread's root, so sibling calls of the same function
add up and a deep recursion is a chain, not a wall of lines. Each line is
`inclusive  self  frame`, both as samples and as a share of the thread.

  --thread N   the Nth thread of the report (1 is the first; `busiest`, the
               default, is the one with the most samples outside waits)
  --under F    only the subtree under the outermost frames whose name
               contains F, merged across every place they occur
  --depth N    print N levels (default 14); deeper samples are summed on a
               `... deeper` line
  --min P      hide a subtree below P percent of the thread (default 1)

Truncation: a report cut short (by `head`, or by a thread's stack being
deeper than the sampler's limit) leaves frames whose samples no child
accounts for. Those are printed as self time, and a node at the deepest
level the report reaches whose samples are all self is marked `[cut?]`,
since its real callees are unknown. A line whose parent is missing
(an indent jump) attaches to the nearest ancestor present.
"""
import re
import sys

LINE = re.compile(r"^([ +!:|]*?)(\d+) (.*)$")
THREAD = re.compile(r"^    (\d+) (Thread_\S+.*)$")
IDLE = (
    "__psynch_cvwait", "__psynch_mutexwait", "__ulock_wait", "__ulock_wait2",
    "mach_msg", "semaphore_wait", "kevent", "__semwait_signal", "nanosleep",
    "__workq_kernreturn", "__sigwait", "sigwait", "__select", "poll", "read",
    "__wait4", "_pthread_join", "__psynch_cvbroad",
)


def short(sym):
    sym = re.sub(r"  \(in [^)]*\).*$", "", sym)
    sym = re.sub(r"\.llvm\.\d+", "", sym)
    sym = re.sub(r" \+ \d+\s*(\[0x[0-9a-f]+\])?\s*$", "", sym)
    sym = re.sub(r"\s+\[0x[0-9a-f]+\].*$", "", sym)
    sym = sym.replace("stitchwort_", "")
    return sym if len(sym) <= 110 else sym[:107] + "..."


class Node:
    __slots__ = ("name", "incl", "self_", "kids", "level")

    def __init__(self, name, level):
        self.name, self.incl, self.self_, self.kids, self.level = name, 0, 0, {}, level


def read_threads(path):
    """Return [(header, total, [(depth, count, name)])] for each thread of the
    Call graph: section; stops at the section's end."""
    threads, in_graph = [], False
    for raw in open(path, errors="replace"):
        raw = raw.rstrip("\n")
        if not in_graph:
            in_graph = raw.startswith("Call graph:")
            continue
        if raw and not raw.startswith(" "):
            break
        m = THREAD.match(raw)
        if m:
            threads.append((m.group(2).strip(), int(m.group(1)), []))
            continue
        m = LINE.match(raw)
        if m and threads:
            threads[-1][2].append(((len(m.group(1)) - 4) // 2, int(m.group(2)), short(m.group(3))))
    return threads


def busy_samples(rows):
    """Samples at leaves that aren't a wait: the thread's real work."""
    child_sum = [0] * len(rows)
    stack = []
    for i, (d, n, _) in enumerate(rows):
        while stack and rows[stack[-1]][0] >= d:
            stack.pop()
        if stack:
            child_sum[stack[-1]] += n
        stack.append(i)
    busy = 0
    for i, (_, n, name) in enumerate(rows):
        own = n - child_sum[i]
        if own > 0 and not any(name == w or name.startswith(w + " ") for w in IDLE):
            busy += own
    return busy


def busiest(threads):
    return max(range(len(threads)), key=lambda i: busy_samples(threads[i][2]))


def build(rows):
    """Merge a thread's rows into a tree keyed by frame name along the path."""
    root = Node("(thread)", 0)
    path = [(-1, root)]  # (row depth, node)
    for d, n, name in rows:
        while len(path) > 1 and path[-1][0] >= d:
            path.pop()
        parent = path[-1][1]
        node = parent.kids.get(name)
        if node is None:
            node = parent.kids[name] = Node(name, parent.level + 1)
        node.incl += n
        parent.incl += n if parent is root else 0
        path.append((d, node))
    for node in walk(root):
        node.self_ = max(0, node.incl - sum(k.incl for k in node.kids.values()))
    return root


def walk(node):
    yield node
    for k in node.kids.values():
        yield from walk(k)


def merge_into(dst, src):
    dst.incl += src.incl
    dst.self_ += src.self_
    for name, k in src.kids.items():
        d = dst.kids.get(name)
        if d is None:
            d = dst.kids[name] = Node(name, dst.level + 1)
        merge_into(d, k)


def relevel(node, level):
    node.level = level
    for k in node.kids.values():
        relevel(k, level + 1)


def under(root, frame):
    """A tree merging the subtrees of the outermost frames named like FRAME."""
    out = Node(f"(under {frame})", 0)

    def find(node):
        for k in node.kids.values():
            if frame in k.name:
                merge_into_named(out, k)
            else:
                find(k)

    def merge_into_named(dst, src):
        d = dst.kids.get(src.name)
        if d is None:
            d = dst.kids[src.name] = Node(src.name, 1)
        merge_into(d, src)
        dst.incl += src.incl

    find(root)
    relevel(out, 0)
    return out


def render(root, total, max_depth, min_pct, deepest):
    lines = []

    def rec(node, depth):
        kids = sorted(node.kids.values(), key=lambda k: -k.incl)
        hidden = deeper = 0
        for k in kids:
            if k.incl * 100.0 < min_pct * total:
                hidden += k.incl
                continue
            if depth >= max_depth:
                deeper += k.incl
                continue
            mark = ""
            if not k.kids and k.self_ == k.incl and k.level >= deepest and k.incl * 100.0 >= min_pct * total:
                mark = "  [cut?]"
            lines.append(
                f"{k.incl:>7} {100.0 * k.incl / total:5.1f}%  {k.self_:>7}  {'  ' * depth}{k.name}{mark}"
            )
            rec(k, depth + 1)
        if deeper:
            lines.append(f"{deeper:>7} {100.0 * deeper / total:5.1f}%  {'':>7}  {'  ' * depth}... deeper")
        if hidden and depth <= max_depth:
            lines.append(f"{hidden:>7} {100.0 * hidden / total:5.1f}%  {'':>7}  {'  ' * depth}... below {min_pct:g}%")

    rec(root, 0)
    return lines


def main(argv):
    args = argv[1:]
    if not args or args[0].startswith("-"):
        sys.exit(__doc__)
    path = args[0]
    rest = args[1:]

    def opt(name, default):
        return rest[rest.index(name) + 1] if name in rest else default

    threads = read_threads(path)
    if not threads:
        sys.exit(f"{path}: no Call graph threads found")
    which = opt("--thread", "busiest")
    idx = busiest(threads) if which == "busiest" else int(which) - 1
    header, _, rows = threads[idx]
    root = build(rows)
    deepest = max((d for d, _, _ in rows), default=0)
    total = root.incl or 1
    scope = f"thread {idx + 1} of {len(threads)}: {header}"
    frame = opt("--under", None)
    if frame:
        root = under(root, frame)
        total_shown = root.incl
        if not total_shown:
            sys.exit(f"no frame containing {frame!r} in {scope}")
        scope += f"; under {frame!r}: {total_shown} of {total} samples"
        total = total_shown
    deepest_level = deepest + 1 if not frame else 10**9  # a sub-tree is re-levelled
    print(f"{scope}\n  inclusive  share    self  frame")
    for line in render(root, total, int(opt("--depth", "14")), float(opt("--min", "1")), deepest_level):
        print(line)


if __name__ == "__main__":
    main(sys.argv)
