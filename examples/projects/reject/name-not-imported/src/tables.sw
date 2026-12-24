namespace Shop.Tables

type Item = { id: Nat }

type Status =
  | Paid
  | Owing

type Row = { cells: List Nat }
