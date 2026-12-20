namespace Probe

def kind (t: Text): Nat := match t with
  | "def" => 1
  | "-" ++ rest => 2
  | _ => 0
