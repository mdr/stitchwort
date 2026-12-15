-- expect-error: E-PARSE
-- As an argument, a constructor with fields needs brackets, built from its
-- fields or as an update.

type Shape =
  | Dot { ref: Nat, id: Text }
  | Circle { ref: Nat, id: Text, text: Text }

def d: Option Shape := Some Dot { ref = 1, id = "a" }

def u (s: Shape): Option Shape := Some Dot { s | ref = 2 }
