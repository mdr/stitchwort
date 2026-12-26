--| The nightly job, and taking on the first admin, keep the rules too.
namespace Billing.Nightly

import Billing.Access (newMember)
import Billing.Model (Agency, Invoices, Line, Role)
import Billing.Reports (late, marked)
import Billing.Rules (Sound, memberAdded, setKeptThat)
import Billing.Steps (listing, saving, transactionKeeps)
import Std (Bool, Date, List, Nat, Result, Sql, Text)

theorem markedKeeps ∀ (seen: Bool) (id: Nat) (lines: List Line) (agency: Agency) (way: Sql.Way) (today: Date)
    (before: Sound seen id lines agency):
    Sql.keeps (left => Sound seen id lines left) agency way (Sql.outcome (() => marked today)) :=
  transactionKeeps (left => Sound seen id lines left) agency way _ before (closed =>
    listing (late today Invoices.table.all |> .whereIs .overdue False |> .orderBy .id) _ (found =>
      saving (Invoices.table.set [Sql.to .overdue True] .id (Sql.isIn (found.map .id))) _ (_ => before) (after saved =>
        setKeptThat seen id lines agency after
          [Sql.to .overdue True]
          (Sql.isIn (found.map .id))
          before
          saved
          (old _ _ => (byComputing, Inl (byComputing, byComputing), draft => draft, notDraft => notDraft)))))

theorem adminKeeps ∀ (seen: Bool) (id: Nat) (lines: List Line) (agency: Agency) (way: Sql.Way)
    (name hash: Text) (role: Role)
    (before: Sound seen id lines agency):
    Sql.keeps
      (left => Sound seen id lines left)
      agency
      way
      (Sql.outcome [r := Text] (() => (newMember name role hash).save)) :=
  match ran: (newMember name role hash).onModel way agency with
    | Err _ => before
    | Ok (made, after) =>
      memberAdded seen id lines agency after name hash role made before
        (Sql.Add.onModelSaved _ way agency after made ran)
