//! `Float` and `Int` arithmetic and comparisons at the values where an
//! inline operation could differ from the runtime's: results compared by
//! their bits, with the answers worked out here. Used, as `small_numbers`
//! is, by the native tests (against the machine) and by `build
//! --optimize`'s (clang against Cranelift).

use num_bigint::BigInt;

const NAN: u64 = 0x7ff8_0000_0000_0000;

fn floats() -> Vec<f64> {
    vec![
        0.0,
        -0.0,
        1.0,
        -1.5,
        f64::from_bits(1),
        f64::MAX,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
    ]
}

/// Those either side of where a double stops holding every whole number, the
/// ties, and the ends of a word.
fn nats() -> Vec<u128> {
    let whole = 1 << 53;
    vec![
        0,
        1,
        whole - 1,
        whole + 1,
        whole + 2,
        whole + 3,
        (1 << 63) - 1,
        1 << 63,
        (1 << 63) + 1024,
        (1 << 63) + 1025,
        (1 << 64) - 1024,
        (1 << 64) - 1,
        1 << 64,
        (1 << 64) + (1 << 11) + 1,
    ]
}

fn ints() -> Vec<BigInt> {
    let mut all: Vec<BigInt> = [0, 1, -1, 2, -2, i64::MAX, i64::MAX - 1]
        .map(BigInt::from)
        .into();
    all.extend([i64::MIN, i64::MIN + 1, 1 << 32, -(1 << 31)].map(BigInt::from));
    all.extend([BigInt::from(1) << 63, (BigInt::from(-1) << 63) - 1]);
    all
}

fn bits(x: f64) -> u64 {
    if x.is_nan() { NAN } else { x.to_bits() }
}

/// The bits as the program shows a result.
fn shown(x: f64) -> String {
    format!("{}{}", bits(x), if x.is_nan() { "=NaN" } else { "" })
}

/// A program that does each operation on every value or pair, and what it
/// prints. Operands reach the operations through lists.
pub fn inline_numbers() -> (String, String) {
    fn list(all: impl IntoIterator<Item = String>) -> String {
        all.into_iter().collect::<Vec<_>>().join(", ")
    }
    let source = format!(
        r#"import Std (Array, Float, IO, Int, List, Nat, Text)

def flag (b: Bool): Nat := if b then 1 else 0

-- The bits, and whether it is the one NaN: `bits` makes any NaN that one, but
-- the total order puts others elsewhere.
def shown (x: Float): Text :=
  "${{x.bits}}${{if Float.leq Float.nan x then (if Float.leq x Float.nan then "=NaN" else ">NaN") else ""}}"

def results (x y: Float): Text :=
  "${{shown (Float.add x y)}} ${{shown (Float.sub x y)}} ${{shown (Float.mul x y)}} ${{shown (Float.div x y)}}"

-- Each comparison as a value, then branched on.
def compared (x y: Float): Text :=
  "${{flag (Float.ieeeLt x y)}}${{flag (Float.ieeeLe x y)}}${{flag (Float.ieeeEq x y)}}${{flag (Float.less x y)}}${{flag (Float.leq x y)}} ${{if Float.ieeeLt x y then "a" else "b"}}${{if Float.ieeeLe x y then "a" else "b"}}${{if Float.ieeeEq x y then "a" else "b"}}${{if Float.less x y then "a" else "b"}}${{if Float.leq x y then "a" else "b"}}"

def unary (x: Float): Text :=
  "${{shown (Float.neg x)}} ${{shown (Float.abs x)}} ${{shown (Float.sqrt x)}}"

-- Rounds twice: rounding once gives 2^-54.
def rounded (x y z: Float): Text :=
  "${{(Float.add (Float.mul x y) z).bits}}"

def eachFloat (xs ys: List Float): List Text :=
  [for x in xs, y in ys => "${{results x y}} ${{compared x y}}"]

def signed (x y: Int): Text :=
  "${{Int.toText (x + y)}} ${{Int.toText (x - y)}} ${{Int.toText (x * y)}}"

def eachInt (xs ys: List Int): List Text :=
  [for x in xs, y in ys => signed x y]

-- The default owns a cell, and the elements do too.
def found (array: Array (List Nat)) (other: List Nat) (index: Nat): Text :=
  "${{array.getOr index other}} ${{other}} ${{array.size}}"

def main(): {{IO}} () :=
  let floats := [{floats}].map Float.ofBits
  let nats := [{nats}]
  let ints := [{ints}]
  IO.print (Text.join (eachFloat floats floats) '\n')
  IO.print (Text.join (floats.map unary) '\n')
  IO.print (rounded (Float.ofBits 4607182418833571840) (Float.ofBits 4607182418833571840) (Float.ofBits 13830554455721902080))
  IO.print (Text.join (nats.map (n => "${{(Float.ofNat n).bits}} ${{Int.toText (Int.OfNat n)}}")) '\n')
  IO.print (Text.join (eachInt ints ints) '\n')
  IO.print (Text.join (ints.map (i => Int.toText (Int.neg i))) '\n')
  IO.print (Text.join ([0, 1, 2, 3, 18446744073709551615, 18446744073709551616].map (found (Array.fromList [[1], [2, 3]]) [7, 8])) '\n')
"#,
        floats = list(floats().iter().map(|x| bits(*x).to_string())),
        nats = list(nats().iter().map(u128::to_string)),
        ints = list(ints().iter().map(|i| format!("({i})"))),
    );

    let mut lines = Vec::new();
    for x in floats() {
        for y in floats() {
            let place = |x: f64| x.total_cmp(&y);
            let holds = [x < y, x <= y, x == y, place(x).is_lt(), place(x).is_le()];
            let said = |yes: char, no: char| -> String {
                holds.map(|b| if b { yes } else { no }).iter().collect()
            };
            let results = [x + y, x - y, x * y, x / y].map(shown);
            lines.push(format!(
                "{} {} {}",
                results.join(" "),
                said('1', '0'),
                said('a', 'b')
            ));
        }
    }
    for x in floats() {
        let results = [-x, x.abs(), x.sqrt()].map(shown);
        lines.push(results.join(" "));
    }
    let x = 1.0 + 2f64.powi(-27);
    let z = -(1.0 + 2f64.powi(-26));
    assert_eq!(x.to_bits(), 4607182418833571840);
    assert_eq!(z.to_bits(), 13830554455721902080);
    assert_eq!((x * x + z, x.mul_add(x, z)), (0.0, 2f64.powi(-54)));
    lines.push("0".to_string());
    for n in nats() {
        lines.push(format!("{} {n}", bits(n as f64)));
    }
    for x in &ints() {
        for y in &ints() {
            lines.push(format!("{} {} {}", x + y, x - y, x * y));
        }
    }
    lines.extend(ints().iter().map(|x| (-x).to_string()));
    lines.extend(["[1]", "[2, 3]"].map(|element| format!("{element} [7, 8] 2")));
    lines.extend(["[7, 8] [7, 8] 2"; 4].map(String::from));
    (source, lines.join("\n"))
}
