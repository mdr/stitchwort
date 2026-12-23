"""Builds each benchmark with the counters in and prints, per program, the
calls of the runtime's primitives by operation beside its instructions."""
import sys, os, subprocess, tomllib, re
H = os.path.dirname(os.path.abspath(__file__)); P = os.environ['OUT']; W = os.path.abspath(f'{H}/../../..')
INT = 'toInt neg add sub mul div mod tdiv tmod fdiv fmod modNat decEq leq less compare natAbs abs toNat toNatChecked sign toText ofText'.split()
FLO = 'add sub mul div rem floor ceil trunc round sqrt ofInt ofNat toText neg abs isNaN isFinite decEq ieeeEq ieeeLt ieeeLe toInt compare leq less fromBits bits'.split()
ARR = 'fromList toList size get getOr getLt set push pop replicate'.split()
NAT = 'add sub mul leq eq divFuel'.split()
def name(a, b):
    t = {0: ('Nat', NAT), 1: ('Int', INT), 7: ('Float', FLO), 10: ('Array', ARR)}.get(a)
    if t: return f'{t[0]}.{t[1][b]}'
    return {2: 'negSucc', 3: 'Int.eq', 4: 'Text.eq', 5: f'Text#{b}', 6: f'Delay#{b}', 8: f'Effect#{b}', 9: f'Hole#{b}', 11: 'tick', 12: 'directEntry'}[a]
sys.path.insert(0, f'{W}/bench/compare'); import compare; compare.OUT = __import__('pathlib').Path(f'{P}/ten/out')
progs = tomllib.load(open(f'{W}/bench/compare/programs.toml', 'rb'))
want = sys.argv[1:]
os.makedirs(f'{P}/ten', exist_ok=True)
for n, e in progs.items():
    if want and n not in want or n == 'null': continue
    file = e['stitchwort'].endswith('.sw'); cwd = W if file else f'{W}/aoc'
    exe = {}
    for kind in ('plain', 'cnt'):
        exe[kind] = f'{P}/ten/{n}.{kind}'
        if os.path.exists(exe[kind]): continue
        env = dict(os.environ)
        if kind == 'cnt':
            os.makedirs(f'{P}/c/ten', exist_ok=True)
            env |= dict(CAPDIR=f'{P}/c/ten', EDIT=f'{H}/count_ops.py', STITCHWORT_CLANG=f'{H}/clangcap')
        r = subprocess.run(['nice', '-n', '15', os.environ['STITCHWORT'], 'build', '--native', '--optimize', e['stitchwort'], '-o', exe[kind]], cwd=cwd, env=env, capture_output=True, text=True)
        if r.returncode: print(n, 'BUILD', r.stderr[-300:]); break
    else:
        if 'source' in e: e['input'] = os.path.relpath(compare.scaled_input(n, e), W)
        stdin = open(f"{W}/{e['input']}") if 'input' in e else subprocess.DEVNULL
        r = subprocess.run(['/usr/bin/time', '-l', exe['plain'], *e.get('args', [])], stdin=stdin, cwd=cwd, capture_output=True, text=True)
        ins = int(re.search(r'(\d+)\s+instructions retired', r.stderr)[1])
        if 'input' in e: stdin = open(f"{W}/{e['input']}")
        r = subprocess.run([exe['cnt'], *e.get('args', [])], stdin=stdin, cwd=cwd, capture_output=True, text=True)
        c = {}
        for m in re.finditer(r'SWOP (\d) (\d+) (\d+) (\d+)', r.stderr):
            k = name(int(m[2]), int(m[3])) + {'0': '', '1': '!', '2': '?'}[m[1]]; c[k] = c.get(k, 0) + int(m[4])
        top = sorted(c.items(), key=lambda x: -x[1])[:7]
        print(f'{n:22} {ins/1e9:6.2f} G  ' + '  '.join(f'{k} {v/1e6:.2f}M' for k, v in top if v > 20000), flush=True)
