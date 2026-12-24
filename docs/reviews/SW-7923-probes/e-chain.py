"""Writes a group of N functions in a ring, each calling the next.
usage: e-chain.py N all|last|none > file.sw
all: every member runs the job (needs its row total); last: only the last
does; none: no member does (no retyping at all, the cost to compare with)."""
import sys
n, which = int(sys.argv[1]), sys.argv[2]
print("""import Std (Fail, IO, Nat)
import Std.Effect (Effects)

type Job (e: Effects): Type = | MkJob (run: () → {Fail | e} Nat)

def runJob (job: Job e): {e} Nat := Fail.orElse 0 (Job.run job)

def seven(): {Fail} Nat := 7
""")
for i in range(n):
    needs = which == "all" or (which == "last" and i == n - 1)
    base = "runJob (MkJob f)" if needs else "Fail.orElse 0 f"
    if which == "none":
        base = str(i)
    print(f"""def g{i} (n: Nat) (f: () → {{Fail | e}} Nat): {{e}} Nat := match n with
  | 0 => {base}
  | Succ k => g{(i + 1) % n} k f + 1
""")
print('def main(): {IO} () := IO.print "${g0 5 seven}"')
