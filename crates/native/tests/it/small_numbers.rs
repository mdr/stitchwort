//! Numbers at the edge of what fits a word, where compiled code goes from its
//! own arithmetic to the runtime's: operands in lists, literals, and numbers
//! that come from two paths. Used by the native
//! tests (against the machine) and by `build --optimize`'s (clang against
//! Cranelift); both compare with the answers worked out here.

use num_bigint::BigInt;

/// The largest small `Nat`.
const MOST: &str = "18446744073709551615";

fn nats() -> Vec<BigInt> {
    let word: BigInt = BigInt::from(1) << 64;
    vec![
        BigInt::from(0),
        BigInt::from(1),
        BigInt::from(2),
        BigInt::from(1) << 32,
        BigInt::from(1) << 63,
        &word - 2,
        &word - 1,
        word.clone(),
        &word + 1,
        BigInt::from(1) << 128,
    ]
}

fn ints() -> Vec<BigInt> {
    let half: BigInt = BigInt::from(1) << 63;
    vec![
        BigInt::from(-1),
        BigInt::from(0),
        BigInt::from(1),
        &half - 1,
        half.clone(),
        -&half,
        -&half - 1,
    ]
}

/// A program that does each operation on every pair of numbers, and what it
/// prints. Operands reach the operations through lists, so none is a
/// literal unless written so.
pub fn small_numbers() -> (String, String) {
    let list = |all: &[BigInt]| {
        let all: Vec<String> = all.iter().map(|n| format!("({n})")).collect();
        all.join(", ")
    };
    let source = format!(
        r#"import Std (IO, Int, List, Nat, Text)

def flag (b: Bool): Nat := if b then 1 else 0

def sums (x: Nat) (y: Nat): Text :=
  "${{x + y}} ${{x - y}} ${{x * y}} ${{x / y}}"

-- Each comparison as a value, then branched on.
def compared (x: Nat) (y: Nat): Text :=
  "${{flag (x ≤ y)}}${{flag (x == y)}}${{flag (x < y)}} ${{if x ≤ y then "a" else "b"}}${{if x == y then "a" else "b"}}${{if x < y then "a" else "b"}}"

-- A number tested on one path, or made there, and used where paths meet.
def joined (x: Nat) (y: Nat): Text :=
  let least := if x ≤ y then x else y
  let one := if x == y then 1 else x
  let next := x + 1
  "${{least + 1}} ${{one + y}} ${{flag (one ≤ y)}} ${{next + y}} ${{next - y}} ${{flag (next == y)}} ${{x + x}} ${{flag ((x + y) - x == y)}}"

def before: Nat → Nat
  | Zero => 7
  | Succ n => n

def steps: Nat → Nat → Nat
  | Zero, n => n
  | Succ _, Zero => 0
  | Succ fuel, Succ n => steps fuel n

def literals (x: Nat): Text :=
  "${{x + 1}} ${{1 + x}} ${{x - 1}} ${{1 - x}} ${{{MOST} - x}} ${{x - {MOST}}} ${{x * 2}} ${{x + 18446744073709551616}} ${{flag (x ≤ {MOST})}} ${{flag (x == 18446744073709551616)}} ${{before x}} ${{steps 3 x}}"

def signed (x: Int) (y: Int): Text :=
  "${{flag (x ≤ y)}}${{flag (x == y)}}${{flag (x < y)}} ${{if x ≤ y then "a" else "b"}}${{if x == y then "a" else "b"}}${{if x < y then "a" else "b"}}"

def each (xs: List Nat) (ys: List Nat): List Text :=
  [for x in xs, y in ys => "${{sums x y}} ${{compared x y}} ${{joined x y}}"]

def eachInt (xs: List Int) (ys: List Int): List Text :=
  [for x in xs, y in ys => signed x y]

def main(): {{IO}} () :=
  let nats := [{nats}]
  let ints := [{ints}]
  IO.print (Text.join (each nats nats) '\n')
  IO.print (Text.join (nats.map literals) '\n')
  IO.print (Text.join (eachInt ints ints) '\n')
"#,
        nats = list(&nats()),
        ints = list(&ints()),
    );

    let zero = BigInt::from(0);
    let one = BigInt::from(1);
    let minus = |x: &BigInt, y: &BigInt| (x - y).max(zero.clone());
    let flag = |b: bool| u8::from(b);
    let compared = |x: &BigInt, y: &BigInt| {
        let holds = [x <= y, x == y, x < y];
        let flags: String = holds.map(|b| if b { '1' } else { '0' }).iter().collect();
        let taken: String = holds.map(|b| if b { 'a' } else { 'b' }).iter().collect();
        format!("{flags} {taken}")
    };
    let mut lines = Vec::new();
    for x in &nats() {
        for y in &nats() {
            let quotient = if *y == zero { zero.clone() } else { x / y };
            let least = x.min(y);
            let made = if x == y { &one } else { x };
            let next = x + 1;
            lines.push(format!(
                "{} {} {} {quotient} {} {} {} {} {} {} {} {} 1",
                x + y,
                minus(x, y),
                x * y,
                compared(x, y),
                least + 1,
                made + y,
                flag(made <= y),
                &next + y,
                minus(&next, y),
                flag(next == *y),
                x + x,
            ));
        }
    }
    let most: BigInt = MOST.parse().expect("a number");
    for x in &nats() {
        lines.push(format!(
            "{} {} {} {} {} {} {} {} {} {} {} {}",
            x + 1,
            x + 1,
            minus(x, &one),
            minus(&one, x),
            minus(&most, x),
            minus(x, &most),
            x * 2,
            x + &most + 1,
            flag(*x <= most),
            flag(*x == &most + 1),
            if *x == zero { BigInt::from(7) } else { x - 1 },
            minus(x, &BigInt::from(3)),
        ));
    }
    for x in &ints() {
        for y in &ints() {
            lines.push(compared(x, y));
        }
    }
    (source, lines.join("\n"))
}
