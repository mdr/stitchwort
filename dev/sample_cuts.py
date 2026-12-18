"""SW-7238: cut a macOS `sample` call graph of `stitchwort run --native PROGRAM`
by cause. Generated code has no symbols under the JIT (frames named ???); the
runtime's helpers do, so a sample is charged to a bucket by its innermost
frame, and the cuts ask what else is on its stack (a closure being freed, an
effect helper, ...). Buckets follow dev/perf_buckets.py.

    /usr/bin/sample PID 8 1 -mayDie -file out.sample
    python3 -I dev/sample_cuts.py out.sample
"""
import re, sys, collections
lines = open(sys.argv[1]).read().split('\n')
start = next(i for i,l in enumerate(lines) if l.startswith('Call graph:'))
end = next(i for i,l in enumerate(lines) if l.startswith('Total number in stack'))
rx = re.compile(r'^([ +!:|]*)(\d+) (.*)$')
nodes=[]
for l in lines[start+1:end]:
    m = rx.match(l)
    if m: nodes.append((len(m.group(1)), int(m.group(2)), m.group(3)))
B=[('effect runtime', r'rt_loop|rt_resume|rt_text_fold|sw_eff_|sw_resume_|sw_state_step|sw_unwind|sw_bind|6effect'),
   ('freeing', r'mi_free|free|drop_glue|4drop|drop_slow|take_children|sw_release|sw_drop|sw_dec'),
   ('allocating', r'malloc|calloc|zalloc|mi_|rust_alloc|sw_ctor|sw_cell_new|sw_regs_new|sw_empty_cell|with_capacity|reserve|grow|no_alloc_shim'),
   ('apply/closures', r'apply|sw_closure|sw_pap|sw_static_closure|sw_global|sw_unary|3Fun3new|3Fun4call')]
def bucket(n):
    if n.startswith('???'): return 'generated code'
    for k,r in B:
        if re.search(r,n): return k
    return 'other'
stack=[]; samples=[]  # (self, [names])
for i,(ind,c,name) in enumerate(nodes):
    while stack and stack[-1][0] >= ind: stack.pop()
    stack.append((ind,name))
    j=i+1
    while j < len(nodes) and nodes[j][0] > ind: j+=1
    sub=nodes[i+1:j]; kids=0
    if sub:
        d=min(n[0] for n in sub); kids=sum(n[1] for n in sub if n[0]==d)
    s=c-kids
    if s>0: samples.append((s,[n for _,n in stack]))
run=[(s,st) for s,st in samples if any(n.startswith('???') for n in st)]
tot=sum(s for s,_ in run); print('samples inside the program', tot, 'of', sum(s for s,st in samples if 'run_on' in ' '.join(st)))
bk=collections.Counter()
for s,st in run: bk[bucket(st[-1])]+=s
for k,v in bk.most_common(): print(f'  {k:16} {100*v/tot:5.1f}%')
def has(st,r): return any(re.search(r,n) for n in st)
def cut(label, pred):
    v=sum(s for s,st in run if pred(st)); print(f'{label:70} {100*v/tot:5.1f}%')
fr=lambda st: bucket(st[-1])=='freeing'
al=lambda st: bucket(st[-1])=='allocating'
cut('freeing, with a closure (Fun) drop on the stack', lambda st: fr(st) and has(st,r'5value3Fun'))
cut('freeing, with a Resume/Handler/effect drop on the stack', lambda st: fr(st) and has(st,r'6effect'))
cut('freeing, under sw_eff_step / sw_bind / sw_resume / sw_state_step', lambda st: fr(st) and has(st,r'sw_eff_|sw_bind|sw_resume_|sw_state_step'))
cut('freeing, called straight from generated code (sw_drop_words etc, no effect helper)', lambda st: fr(st) and not has(st,r'sw_eff_|sw_bind|sw_resume_|sw_state_step|sw_apply'))
cut('allocating, under sw_closure/sw_pap', lambda st: al(st) and has(st,r'sw_closure|sw_pap'))
cut('allocating, under effect helpers', lambda st: al(st) and has(st,r'sw_eff_|sw_bind|sw_resume_|sw_state_step'))
cut('allocating, under sw_cell_new / sw_ctor', lambda st: al(st) and has(st,r'sw_cell_new|sw_ctor'))
cut('anything under sw_eff_step', lambda st: has(st,r'sw_eff_step'))
cut('anything under sw_bind', lambda st: has(st,r'sw_bind'))
cut('anything under sw_apply_prepare', lambda st: has(st,r'sw_apply_prepare'))
cut('anything under sw_closure', lambda st: has(st,r'sw_closure'))
cut('anything under sw_prim', lambda st: has(st,r'sw_prim'))
cut('anything under any sw_* helper (not top-level generated code self time)', lambda st: has(st,r'^sw_'))
names=collections.Counter()
for s,st in run:
    for n in st:
        if n.startswith('sw_'): names[n.split()[0]]+=s
print('inclusive by helper (overlapping):', ', '.join(f'{n} {100*v/tot:.1f}%' for n,v in names.most_common(16)))
