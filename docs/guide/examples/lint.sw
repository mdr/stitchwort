type Reading = | Valid (value: Nat) | Garbled (text: Text) | Missing

def valid (readings: List Reading): List Nat := readings.filterMap (reading =>
  match reading with
    | Valid value => Some value
    | _ => None)

@[allow "matches"]
def score (readings: List Reading): List Nat := readings.map (reading =>
  match reading with
    | Valid value => value
    | _ => 0)
