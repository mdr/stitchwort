"""Writes about 2 MB of notes: python3 make_notes.py FOLDER [COUNT]. The same every time."""
import pathlib, random, sys
folder, count = pathlib.Path(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 60
folder.mkdir(parents=True, exist_ok=True)
r = random.Random(1)
words = 'tea milk "strong" a<b R&D café naïve 日本 😀 kettle leaf 5>4 it\'s water cup'.split()
def text(n):
    out = []
    for _ in range(n):
        w, k = r.choice(words), r.random()
        out.append(f"*{w} {w}*" if k < .05 else f"`{w}`" if k < .1 else f"[{w}](https://example.org/?q={w}&x=1)" if k < .13
                   else f"[{w}][note {r.randrange(count)}]" if k < .16 else w)
    return " ".join(out)
for i in range(count):
    lines = [f"# Note {i} {text(3)}", ""]
    while sum(len(l.encode()) + 1 for l in lines) < 2_000_000 // count:
        k = r.random()
        if k < .15: lines += [f"## {text(4)}", "", f"### {text(3)}", ""]
        elif k < .4: lines += [("- " if j % 3 == 0 else "  - ") + text(8) for j in range(r.randrange(1, 9))] + [""]
        elif k < .5: lines += ["```", *[f"  if a < {j} && b: \"{text(4)}\"" for j in range(5)], "```", ""]
        else: lines += [text(14) for _ in range(r.randrange(1, 7))] + [""]
    (folder / f"note {i}.md").write_text("\n".join(lines) + "\n")
