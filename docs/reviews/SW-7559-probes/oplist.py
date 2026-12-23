import re,sys
# ops called, in order, for each body
for f in sys.argv[1:]:
    cur=None;consts={};out=[]
    names={}
    for l in open(f):
        m=re.search(r' f(\d+)\(.*__asm__\("_(.*)"\)',l)
        if m and l.rstrip().endswith(';'): names[m[1]]=m[2]
        m=re.match(r'(?:HIDDEN )?(?:BODY )?\S+ f(\d+)\(.*\{$',l)
        if m:
            if out: print(names.get(cur,cur),out)
            cur=m[1];out=[];consts={}
        m=re.match(r'\s*(v\d+) = 0x([0-9a-f]+)ull;',l)
        if m: consts[m[1]]=int(m[2],16)
        m=re.match(r'\s*(?:v\d+ = )?f(\d+)\((.*)\);',l)
        if m and names.get(m[1]) in('sw_prim','sw_prim_owned','sw_test'):
            a=m[2].split(', '); out.append(('T' if names[m[1]]=='sw_test' else 'O' if 'owned' in names[m[1]] else '')+str(consts.get(a[1],a[1])))
    if out: print(names.get(cur,cur),out)
