"""Rewrites calls of the runtime's `sw_prim` in the C that `build --optimize`
gives clang, so that chosen operations run in line on operands of the expected
kind (what a template in n1.rs would emit) and call the runtime otherwise.
OPS=number:kind,... (the numbers are the program's own, see oplist.py).
kinds: add sub mul div sqrt ofnat size"""
import os, re, sys
ops = dict((int(a), b) for a, b in (x.split(':') for x in os.environ['OPS'].split(',')))
path = sys.argv[1]
lines = open(path).read().split('\n')
prim = None
for l in lines:
    m = re.match(r'void (f\d+)\(.*__asm__\("_sw_prim"\);', l)
    if m: prim = m[1]
if prim is None: sys.exit(0)
out = []; n = 0
i = 0
call = re.compile(r'  %s\((v\d+), (v\d+), (v\d+), (v\d+), (v\d+)\);' % prim)
for i, l in enumerate(lines):
    out.append(l)
    m = call.match(l)
    if not m: continue
    # the block back to the op's constant
    j = len(out) - 2
    while not re.match(r'  %s = 0x' % m[2], out[j]):
        j -= 1
        if len(out) - j > 60: j = None; break
    if j is None: continue
    op = int(re.search(r'= 0x([0-9a-f]+)', out[j])[1], 16)
    kind = ops.get(op)
    if not kind: continue
    block = out[j:-1]
    adr = {}; words = {}; order = []
    for b in block:
        a = re.match(r'  (v\d+) = \(u64\)ss0 \+ (\d+);', b)
        if a: adr[a[1]] = int(a[2])
        a = re.match(r'  \*\(M64 \*\)\((v\d+) \+ (0|8|16)\) = (v\d+);', b)
        if a and a[1] in adr: words[(adr[a[1]], int(a[2]))] = a[3]
    outv = m[5]
    argc = 1 if kind in ('sqrt', 'ofnat', 'size') else 2
    w = [(words[(24*k, 0)], words[(24*k, 8)]) for k in range(argc)]
    rest = lines[i+1:i+4]
    # an operation that charges steps has more after its call: leave it
    r = [re.match(r'  (v\d+) = \*\(const M64 \*\)\(%s \+ %d\);' % (outv, o), x) for o, x in zip((0, 8, 16), rest)]
    if not all(r): continue
    r = [x[1] for x in r]
    keep = [b for b in block if not re.match(r'  \*\(', b)]
    stores = [b for b in block if re.match(r'  \*\(', b)]
    tag = {'ofnat': 1, 'size': 11}.get(kind, 6)
    test = ' & '.join('((u8)%s == %d)' % (a, tag) for a, _ in w)
    dbl = lambda v: '({ u64 q_ = %s; double d_; __builtin_memcpy(&d_, &q_, 8); d_; })' % v
    A = dbl(w[0][1]); B = dbl(w[1][1]) if argc == 2 else None
    e = {'add': f'{A} + {B}', 'sub': f'{A} - {B}', 'mul': f'{A} * {B}', 'div': f'{A} / {B}',
         'sqrt': f'__builtin_sqrt({A})', 'ofnat': f'(double){w[0][1]}'}.get(kind) if argc == 2 or kind in ('sqrt', 'ofnat') else None
    # clang's frame report names functions by line, so the lines stay put
    span = len(out) - j
    del out[j:]
    new = keep[:]
    if kind == 'size':
        fast = f'{r[0]} = 1; {r[1]} = *(const M64 *)({w[0][1]} + 32); {r[2]} = 0;'
    else:
        fast = f'double x_ = {e}; if (COLD(x_ != x_)) {r[1]} = 0x7ff8000000000000ull; else __builtin_memcpy(&{r[1]}, &x_, 8); {r[0]} = 6; {r[2]} = 0;'
    new.append('  if (WARM(%s)) { %s } else {' % (test, fast))
    # ELSE=trap: an operand of another kind can't happen in a program that
    # type-checks (the runtime panics), so nothing joins the fast path again.
    # ELSE=assume: the same without the test, as declared types would allow.
    how = os.environ.get('ELSE') if kind != 'ofnat' else None
    if how == 'trap': new += ['__builtin_trap(); }']
    elif how == 'assume': new += ['__builtin_unreachable(); }']
    else: new += stores + [l] + rest + ['  }']
    out += [' '.join(new)] + [''] * (span - 1)
    # drop the three loads that follow
    for k in (1, 2, 3): lines[i+k] = ''
    n += 1
# FIELDS=n: the fields of a cell of n fields are Floats, as a declared type says
nf = int(os.environ.get('FIELDS', 0))
if nf:
    text = '\n'.join(out); cells = set(re.findall(r'= \*\(const M64 \*\)\((v\d+) \+ %d\);' % (16 + 24 * (nf - 1)), text))
    def f(m):
        if m[2] in cells and (int(m[3]) - 16) % 24 == 0 and 0 <= (int(m[3]) - 16) // 24 < nf: return m[0] + ' if ((u8)%s != 6) __builtin_unreachable();' % m[1]
        return m[0]
    out = [re.sub(r'(v\d+) = \*\(const M64 \*\)\((v\d+) \+ (\d+)\);', f, l) for l in out]
open(path, 'w').write('\n'.join(out))
print(path.split('/')[-1], n, 'calls in line', file=sys.stderr)
