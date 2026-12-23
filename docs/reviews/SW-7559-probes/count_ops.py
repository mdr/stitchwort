"""Makes every call of `sw_prim`, `sw_prim_owned` and `sw_test` in the C count
itself by operation; the program prints the counts on stderr when it ends."""
import re, sys
p = sys.argv[1]; s = open(p).read()
names = {}
for m in re.finditer(r' (f\d+)\([^)]*\) __asm__\("_(sw_prim|sw_prim_owned|sw_test)"\);', s): names[m[1]] = m[2]
if not names: sys.exit(0)
def sub(m):
    h = {'sw_prim': 0, 'sw_prim_owned': 1, 'sw_test': 2}[names[m[2]]]
    return f'  swcount({h}, v0, {m[3]}); {m[1] or ""}{m[2]}(v0, {m[3]},'
s = re.sub(r'^  (v\d+ = )?(%s)\(v0, (v\d+),' % '|'.join(names), sub, s, flags=re.M)
head = ('extern int dprintf(int, const char *, ...); __attribute__((weak)) unsigned long long swcnt[3][4096]; __attribute__((weak)) unsigned short swkind[4096]; __attribute__((weak)) int swdone; '
 'static inline void swcount(int h, unsigned long long c, unsigned op) { swcnt[h][op]++; swkind[op] = *(const unsigned short *)(*(const unsigned long long *)(*(const unsigned long long *)(c + 80) + 24) + 2 * op); } '
 '__attribute__((destructor)) static void swdump(void) { if (swdone) return; swdone = 1; for (int h = 0; h < 3; h++) for (int i = 0; i < 4096; i++) if (swcnt[h][i]) dprintf(2, "SWOP %d %d %d %llu\\n", h, swkind[i] & 255, swkind[i] >> 8, swcnt[h][i]); } ')
open(p, 'w').write(head + s)
