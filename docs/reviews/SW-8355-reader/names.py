# names.py FILE OUTBEFORE OUTNEW: which declarations each refuses, and the two differences.
import re,sys
src=open(sys.argv[1]).read().split('\n')
def decl(l):
    while l>0:
        m=re.match(r'\s{0,2}(?:def|theorem|instance|type|test|let rec)\s+("[^"]*"|\S+)',src[l-1])
        if m and not src[l-1].startswith('   '): return m.group(1)
        l-=1
    return '?'
def bad(p):
    t=open(p,errors='replace').read(); r={}
    for m in re.finditer(r'\[([A-Z]-[A-Z0-9-]+)\] Error[\s\S]*?─\[ \S+?:(\d+):\d+',t):
        r.setdefault(decl(int(m.group(2))),m.group(1))
    return r
b,n=bad(sys.argv[2]),bad(sys.argv[3])
print('  refused by both:',' '.join(sorted(k for k in b if k in n)) or '-')
print('  NEWLY REFUSED: ',' '.join(k+'('+n[k]+')' for k in n if k not in b) or '-')
print('  newly accepted:',' '.join(k for k in b if k not in n) or '-')
