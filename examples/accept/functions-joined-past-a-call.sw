-- A list's functions get the abilities of them all, though a function in a
-- call is what differs. The call's error is worded by trying its two
-- arguments the other way round, which meets another difference, one that no
-- wider type would mend: that isn't the program's (SW-8890).
import Std (Nat, Text)

ability Zed where
  zed: () → {Zed} Nat

ability Amb where
  amb: () → {Amb} Nat

def onlyZed (n: Nat): {Zed} Nat := zed() + n

def onlyAmb (n: Nat): {Amb} Nat := amb() + n

def zedText (t: Text): {Zed} Text := "${t}${zed()}"

def after [r: Std.Effect.Effects] (first: Text → {r} Text) (next: Nat → {r} Nat): Nat → {r} Nat := next

def single [r: Std.Effect.Effects] (next: Nat → {r} Nat): Nat → {r} Nat := next

def one (): Nat := [onlyZed, single onlyAmb].length

def two (): Nat := [onlyZed, after zedText onlyAmb].length
