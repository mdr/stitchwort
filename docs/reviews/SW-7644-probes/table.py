# table.py N > file: a list literal of N arithmetic elements, summed
import sys
k = int(sys.argv[1])
xs = ', '.join(f'n * {i%7+2} + a + {i}' for i in range(k))
print(f'''import Std (List, Nat)
def table (n a: Nat): List Nat := [{xs}]
def main(): {{IO}} () :=
  let n := IO.readAll().length
  IO.print "${{(table (n + 3) (n + 5)).sum}}"''')
