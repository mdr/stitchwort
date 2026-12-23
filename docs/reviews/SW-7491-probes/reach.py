"""reach.py: which of SW-7487's sites a walker copy reaches, by which producers it knows. A site is reached
when every list in its chain has a known producer and a consumer that walks the list once, front to back."""
import collections, csv, os
rows = list(csv.DictReader(open(os.path.dirname(os.path.abspath(__file__)) + "/../SW-7487-sites.tsv"), delimiter="\t"))
RULED_OUT = {"used twice", "effects", "consumer needs the whole list", "producer is sort/unique/reverse"}
def reached(row, known, own=True):
    if row["why_not"] in RULED_OUT or row["pure"] != "yes": return False
    steps = [s.strip() for s in row["chain"].split(">")]
    return all(s in known for s in steps[:-1]) and (own or not steps[-1].startswith("own:"))
def show(name, known, own=True):
    hit = [r for r in rows if reached(r, known, own)]; loops = [r for r in hit if r["loop"] == "loop"]
    trees = collections.Counter(r["file:line"].split("/")[0] for r in hit)
    print(f"{name:52} {len(hit):4} of {len(rows)} ({100*len(hit)/len(rows):.0f}%), loops {len(loops):3} of 226 ({100*len(loops)/226:.0f}%)  {dict(trees)}")
    return hit
if __name__ == "__main__":
    known = set()
    for add in (["map"], ["filter"], ["range"], ["withIndex"], ["take", "drop", "takeWhile"], ["append"], ["filterMap"], ["toList", "keys", "values", "entries"], ["flatMap"]):
        known |= set(add); show("+ " + ", ".join(add), known)
    core = {"map", "filter", "range"}
    show("map, filter, range; library consumers only", core, own=False)
    hit = [r for r in rows if reached(r, core)]
    print(collections.Counter(r["consumer"] if not r["consumer"].startswith("own") else "own" for r in hit).most_common())
    print("odd chains:", collections.Counter(r["chain"] for r in rows if " " in r["producer"]).most_common(5))
    print("\nLess what the note refuses: consumers that don't walk once (toMap, joinWith, toArray, ...), and drop alone, which makes no list")
    NOT_WALKERS = {"toMap", "joinWith", "toArray", "Grid.of", "isDistinct", "(let used twice)", "fromNeighbours"}
    def under(row, known):
        steps = [s.strip() for s in row["chain"].split(">")]
        return reached(row, known) and steps[-1] not in NOT_WALKERS and any(s != "drop" for s in steps[:-1])
    known = set()
    for add in (["map", "filter"], ["range"], ["withIndex"], ["take", "drop", "takeWhile"], ["append"], ["filterMap"], ["toList", "keys", "values", "entries"]):
        known |= set(add); hit = [r for r in rows if under(r, known)]; loops = [r for r in hit if r["loop"] == "loop"]
        print(f"+ {', '.join(add):40} {len(hit):4} ({100*len(hit)/416:.0f}%), loops {len(loops):3} ({100*len(loops)/226:.0f}%)", dict(collections.Counter(r["file:line"].split("/")[0] for r in hit)))
        if "append" in known and "filterMap" not in known: chosen = loops
    if "-v" in os.sys.argv:
        for r in chosen: print(r["file:line"], r["chain"], sep="\t")
