"""Ceilings, by hand: a loop on small numbers put at the entry of one function
in the C `build --optimize` gives clang. It takes the turns whose values are
small and leaves everything else (big numbers, limits, shared arrays) to the
code after it, before changing anything, so results, steps and ticks agree.
LOOP=chain:chainLength.description or LOOP=reverse:Main.reverse.%step[0]"""
import os, re, sys
kind, name = os.environ['LOOP'].split(':', 1)
p = sys.argv[1]; L = open(p).read().split('\n')
num = None
for l in L:
    m = re.match(r'HIDDEN BODY R3 f(\d+)\(.*\) __asm__\("_(.*)#\d+"\);', l)
    if m and name in m[2] and '/value' not in m[2]: num = m[1]
CH = '''if ((u8)v2 == 1 && (u8)v5 == 1) { u64 n = v3, k = v6; M64 *tk = (M64 *)*(const M64 *)(v0 + 184); u64 lim = *(const M64 *)(v0 + 8);
 for (;;) { u64 m; if (n == 1) { return (R3){1, k, 0}; } if (n - (n / 2) * 2 == 0) m = n / 2; else { if (__builtin_mul_overflow(3, n, &m) || __builtin_add_overflow(m, 1, &m)) break; }
 if (k == ~0ull || tk[0] >= tk[1] || lim == 0) break; tk[0]++; sw_pinned = lim - 1; n = m; k++; } v3 = n; v6 = k; }'''
RV = '''if ((u8)v2 == 11 && (u8)v5 == 1 && (u8)sw_args[0] == 1) { u64 lo = v6, hi = sw_args[1]; u64 len = *(const M64 *)(v3 + 32), at = *(const M64 *)(v3 + 24);
 if (*(const M64 *)v3 == 1 && hi < len) { u64 st = sw_pinned; while (lo < hi && st >= 2) { M64 *a = (M64 *)(at + lo * 24), *b = (M64 *)(at + hi * 24);
 u64 x0 = a[0], x1 = a[1], x2 = a[2]; a[0] = b[0]; a[1] = b[1]; a[2] = b[2]; b[0] = x0; b[1] = x1; b[2] = x2; lo++; hi--; st -= 2; __asm__("" : "+r"(lo)); }
 sw_pinned = st; if (lo >= hi) return (R3){v2, v3, v4}; v6 = lo; sw_args[1] = hi; } }'''
if num is None: sys.exit(0)
inside = False
for i, l in enumerate(L):
    if re.match(r'HIDDEN BODY R3 f%s\(u64 a0' % num, l): inside = True
    if inside and l.strip() == 'v7 = a7;':
        L[i] = l + ' ' + ' '.join((CH if kind == 'chain' else RV).split('\n')); print('fast loop in', p, file=sys.stderr); inside = False
open(p, 'w').write('\n'.join(L))
