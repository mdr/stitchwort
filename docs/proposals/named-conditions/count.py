import re, sys, os
for root in sys.argv[1:]:
    n_named = n_any = n_or = 0
    for dp, _, fs in os.walk(root):
        for f in fs:
            if not f.endswith('.sw'): continue
            p = os.path.join(dp, f)
            L = open(p, encoding='utf-8').read().split('\n')
            for i, l in enumerate(L[:-1]):
                a = re.match(r'^(\s*)(?:.*\s)?if (.*) then\s*$', l)
                b = re.match(r'^\s*if (.*) then', L[i+1])
                if a and b:
                    n_any += 1
                    isn = re.match(r'[A-Za-z_]\w*: ', a.group(1+1))
                    if isn: n_named += 1
                    print(f"NEST {p}:{i+1}"); print('\n'.join('    '+x for x in L[i:i+7]))
                # or-shape: `if A then X` ... `else if B then X` on single lines
                a = re.match(r'^\s*(?:.*\s)?if (.*) then (.+)$', l)
                b = re.match(r'^\s*else if (.*) then (.+)$', L[i+1])
                if a and b and a.group(2).strip() == b.group(2).strip():
                    n_or += 1
                    print(f"OR {p}:{i+1}"); print('\n'.join('    '+x for x in L[i:i+3]))
    print('TOTAL', root, dict(nested_any=n_any, nested_named=n_named, or_shape=n_or))
