-- Lists of functions with different abilities, each inside a `match` in the
-- next: every one is widened once, so this takes a fraction of a second.
-- Where an inner list was checked twice at each level it took over a minute
-- (SW-8109).
import Std (List, Nat)

ability Zed where
  zed: () → {Zed} Nat

ability Amb where
  amb: () → {Amb} Nat

def onlyZed (n: Nat): {Zed} Nat := zed() + n

def onlyAmb (n: Nat): {Amb} Nat := amb() + n

def deep (): Nat :=
  let fs := [
    onlyZed,
    (match [
      onlyZed,
      (match [
        onlyZed,
        (match [
          onlyZed,
          (match [
            onlyZed,
            (match [
              onlyZed,
              (match [
                onlyZed,
                (match [
                  onlyZed,
                  (match [
                    onlyZed,
                    (match [
                      onlyZed,
                      (match [
                        onlyZed,
                        (match [
                          onlyZed,
                          (match [onlyZed, onlyAmb].length with
                            | 0 => onlyZed
                            | _ => onlyAmb)
                        ].length with
                          | 0 => onlyZed
                          | _ => onlyAmb)
                      ].length with
                        | 0 => onlyZed
                        | _ => onlyAmb)
                    ].length with
                      | 0 => onlyZed
                      | _ => onlyAmb)
                  ].length with
                    | 0 => onlyZed
                    | _ => onlyAmb)
                ].length with
                  | 0 => onlyZed
                  | _ => onlyAmb)
              ].length with
                | 0 => onlyZed
                | _ => onlyAmb)
            ].length with
              | 0 => onlyZed
              | _ => onlyAmb)
          ].length with
            | 0 => onlyZed
            | _ => onlyAmb)
        ].length with
          | 0 => onlyZed
          | _ => onlyAmb)
      ].length with
        | 0 => onlyZed
        | _ => onlyAmb)
    ].length with
      | 0 => onlyZed
      | _ => onlyAmb)
  ]
  fs.length

test "each list has two" := deep () = 2
