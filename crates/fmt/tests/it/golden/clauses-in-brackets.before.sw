-- One alternative keeps its line in brackets inside an arm (S20).
def f (o: Option Nat): Nat := match o with
  | Some x =>
    g
      [
        match x with
          | Err e => e,
        2
      ]
      (match x with | Err e => e,1)
  | None => { r | a = match x with
      | Err e => e }
  | Other => (match x with
      | Err e => match e with | Err d => d, 1)

-- What heads a call in brackets has its lines at 2 (S23).
def block: Nat :=
  (
        let x := 1
        x) y

def filled: Nat :=
  (
        let x := 1
        x).f y z (g x)

def lambda: Nat :=
  ((n =>
        let x := 1
        x + n)) y

def arms: Nat :=
  ((match n with
        | 0 => a
        | _ => b)) y
