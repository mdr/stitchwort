//! The tail-call programs, shared with `crates/cli/tests/running/optimize.rs`.

/// A program for each calling shape of a tail call: `{N}` is the number of
/// iterations. Each prints a number that depends on every iteration.
pub(crate) fn tail_shapes() -> Vec<(&'static str, &'static str)> {
    vec![
        (
            "direct",
            r#"import Std (IO)

def spin: Nat → Nat → Nat
  | Zero, acc => acc
  | Succ n, acc => spin n (acc + n)

def main(): {IO} () :=
  IO.print "${spin {N} 0}"
"#,
        ),
        (
            "through a function value picked at each step",
            r#"import Std (IO)

def left (k: Nat) (acc: Nat): Nat := acc + k
def right (k: Nat) (acc: Nat): Nat := acc + 2 * k

def through (f: Nat → Nat → Nat) (k: Nat) (acc: Nat): Nat := f k acc

def drive: Nat → Nat → Nat
  | Zero, acc => acc
  | Succ n, acc => drive n (through (if n % 2 == 0 then left else right) n acc)

def main(): {IO} () :=
  IO.print "${drive {N} 0}"
"#,
        ),
        (
            "through a function value (a tail apply in each iteration)",
            r#"import Std (IO)

def leaf (k: Nat) (acc: Nat): Nat := acc + k

def through (f: Nat → Nat → Nat) (k: Nat) (acc: Nat): Nat := f k acc

def drive: Nat → Nat → Nat
  | Zero, acc => acc
  | Succ n, acc => drive n (through leaf n acc)

def main(): {IO} () :=
  IO.print "${drive {N} 0}"
"#,
        ),
        (
            "mutual recursion",
            r#"import Std (IO)

def ping: Nat → Nat → Nat
  | Zero, acc => acc
  | Succ n, acc => pong n (acc + 1)

def pong: Nat → Nat → Nat
  | Zero, acc => acc + 7
  | Succ n, acc => ping n (acc + 2)

def main(): {IO} () :=
  IO.print "${ping {N} 0}"
"#,
        ),
        (
            "next to runtime helpers",
            r#"import Std (IO, List)

def big: Nat := 18446744073709551616

def mixed: Nat → List Nat → Nat → Nat
  | Zero, xs, acc => acc
  | Succ n, Nil, acc => mixed n [acc] acc
  | Succ n, Cons x _, acc =>
    let y := (x + big) - big
    mixed n [y + 1, n] (acc + y)

def main(): {IO} () :=
  IO.print "${mixed {N} [] 0}"
"#,
        ),
        (
            "wide argument lists",
            r#"import Std (IO)

def wide: Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | Zero, a, b, c, d, e, f, g, h, i, j, k, l, m => a + b + c + d + e + f + g + h + i + j + k + l + m
  | Succ n, a, b, c, d, e, f, g, h, i, j, k, l, m =>
    wide n b c d e f g h i j k l m (a + 1)

def main(): {IO} () :=
  IO.print "${wide {N} 1 2 3 4 5 6 7 8 9 10 11 12 13}"
"#,
        ),
        (
            "to a wider callee than the caller's",
            r#"import Std (IO)

def narrow: Nat → Nat → Nat
  | Zero, a => a
  | Succ n, a => wider n a 1 2 3 4 5 6 7 8 9 10 11 12 13 14

def wider: Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | n, a, b, c, d, e, f, g, h, i, j, k, l, m, o, p =>
    narrow n (a + b + c + d + e + f + g + h + i + j + k + l + m + o + p)

def main(): {IO} () :=
  IO.print "${narrow {N} 0}"
"#,
        ),
        (
            "from a frame with live registers to free",
            r#"import Std (IO, List)

def total: List Nat → Nat
  | [] => 0
  | Cons x rest => x + total rest

def live: Nat → List Nat → Nat → Nat
  | Zero, xs, acc => acc + total xs
  | Succ n, xs, acc =>
    let ys := [n, acc]
    let zs := Cons acc ys
    let a := total ys
    let b := total zs
    let c := total xs
    live n [a + 1, b] ((acc + a + b + c) - (a + b + c) + 1)

def main(): {IO} () :=
  IO.print "${live {N} [] 0}"
"#,
        ),
    ]
}
