#!/usr/bin/env bash
# Checks tools/fmt/GLOSSARY.md and PROOF-MAP.md against the sources: every `name` (path.sw:N) reference must
# name an existing file whose line N holds the name (its last dotted part), and every path in a PROOF-MAP link
# must exist. Run from anywhere: dev/check-glossary.sh. Prints each bad reference; exit 1 if any.
# With --fix, a reference whose line no longer holds its name is first rewritten to the line that declares the
# name (the nearest to the old one, if several do); one the file doesn't declare is left, and printed as bad.
set -euo pipefail
cd "$(dirname "$0")/.."
exec python3 -I - "$@" <<'PY'
import re, sys, pathlib
root = pathlib.Path('.')
roots = [root / 'src', root / '../..']
def find(path):
    for r in roots:
        for cand in (r / path,):
            if cand.is_file():
                return cand
    return None
fix = sys.argv[1:] == ['--fix']
if sys.argv[1:] and not fix:
    sys.exit('usage: dev/check-glossary.sh [--fix]')
bad = 0
ref = re.compile(r'`([^`]+)`\s*\(([\w/.-]+\.sw):(\d+)((?:,\s*\d+)*)\)')
def last_part(name):
    return name.split('.')[-1].split()[0]
def holds(lines, line, name):
    return line <= len(lines) and last_part(name) in lines[line - 1]
# Where `name` is declared: by its full name, a longer one that ends in it, or as a constructor or a field.
def declared(lines, name):
    full, last = re.escape(name.split()[0]), re.escape(last_part(name))
    keyword = r'^\s*(?:\w+ )*(?:def|theorem|type|data|record|alias|interface|instance|ability) '
    for pattern in (keyword + full + r'(?![\w.])', keyword + r'(?:[\w.]+\.)?' + last + r'(?![\w.])',
                    r'^\s*(?:[|{,]\s*)?' + last + r'(?![\w.])\s*(?::|\(|$)'):
        found = [n for n, line in enumerate(lines, 1) if re.search(pattern, line)]
        if found:
            return found
    return []
def moved(doc):
    def placed(m):
        name, path, line = m.group(1), m.group(2), int(m.group(3))
        f = find(path)
        if f is None:
            return m.group(0)
        lines = f.read_text().split('\n')
        found = [] if holds(lines, line, name) else declared(lines, name)
        if not found:
            return m.group(0)
        now = min(found, key=lambda n: abs(n - line))
        print(f'{doc}: `{name}` {path}:{line} -> {now}')
        text, start = m.group(0), m.start()
        return text[:m.start(3) - start] + str(now) + text[m.end(3) - start:]
    return placed
for doc in ('GLOSSARY.md', 'PROOF-MAP.md'):
    if not pathlib.Path(doc).is_file():
        continue
    text = pathlib.Path(doc).read_text()
    if fix:
        updated = ref.sub(moved(doc), text)
        if updated != text:
            pathlib.Path(doc).write_text(updated)
            text = updated
    for m in ref.finditer(text):
        name, path, line = m.group(1), m.group(2), int(m.group(3))
        f = find(path)
        if f is None:
            print(f'{doc}: no file {path}'); bad += 1; continue
        lines = f.read_text().split('\n')
        if not holds(lines, line, name):
            print(f'{doc}: `{name}` not on {path}:{line}'); bad += 1
    for m in re.finditer(r'\]\((src/[\w/.-]+\.sw)\)', text):
        if not (root / m.group(1)).is_file():
            print(f'{doc}: broken link {m.group(1)}'); bad += 1
mp = pathlib.Path('PROOF-MAP.md')
if mp.is_file():
    seen = {}
    for row in mp.read_text().split('\n'):
        m = re.match(r'\| \*\*(G-[\w-]+)\*\*', row)
        if not m:
            continue
        for pat in re.findall(r'`([\w/*]+\.sw)`', row):
            hits = sorted((root / 'src').glob(pat))
            if not hits:
                print(f'PROOF-MAP.md: {m.group(1)}: {pat} matches no file'); bad += 1
            for h in hits:
                if h in seen and seen[h] != m.group(1):
                    print(f'PROOF-MAP.md: {h} in {seen[h]} and {m.group(1)}'); bad += 1
                seen[h] = m.group(1)
    for f in sorted((root / 'src').rglob('*.sw')):
        if 'Tests' not in f.parts and f not in seen:
            print(f'PROOF-MAP.md: {f.relative_to(root / "src")} is in no group'); bad += 1
print('ok' if bad == 0 else f'{bad} bad references')
sys.exit(1 if bad else 0)
PY
