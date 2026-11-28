-- One lambda for each of the three clause-lambda lints.
namespace Probe

type Op = | Add | Multiply

def costs (operators: List Op): List Nat := operators.map (op =>
  match op with
    | Add => 1
    | Multiply => 2)

def adds (operators: List Op): List Op := operators.filter (op =>
  match op with
    | Add => True
    | _ => False)

def addCosts (operators: List Op): List Nat := operators.filterMap (op =>
  match op with
    | Add => Some 1
    | _ => None)
