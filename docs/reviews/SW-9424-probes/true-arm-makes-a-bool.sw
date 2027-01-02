import Std (Date, List, Nat, Option, Text)
type Ending = | Forever | Until (last: Date) | Times (count: Nat)
type Rep = { rule: Nat, ending: Ending, except: List Date }
def DateFits (date: Date): Prop := 1 ≤ date.year ∧ date.year ≤ 9999
def RepFits (rep: Rep): Prop :=
  rep.rule ≠ 0
    ∧ (match rep.ending with
      | Until last => DateFits last
      | _ => True)
    ∧ List.All DateFits rep.except
theorem dateBack ∀ (date: Date) (h: DateFits date): Date.read date.text = Some date := Date.readText date h
theorem use ∀ (last: Date) (rule: Nat) (except: List Date) (h: RepFits { rule, ending = Until last, except }):
    Date.read last.text = Some last :=
  dateBack last h.right.left
