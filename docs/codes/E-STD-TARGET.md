# E-STD-TARGET: No standard-library file or folder of that name

`check --std TARGET` checks library files by name: a path under `std/` (`Nat/Arith.sw`), a folder (`Nat`, every file below it), or a namespace spelled with dots (`Std.Nat.Arith`, or `Nat.Arith`), with `Std` alone for every file. A target that names none of them — a typo, or a namespace that has no file of that name — is refused. Name one as `Nat/Arith.sw`, `Nat` or `Std.Nat.Arith`.
