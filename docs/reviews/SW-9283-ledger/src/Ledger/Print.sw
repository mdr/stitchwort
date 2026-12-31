-- Writing the books as a file that reads back as them.
namespace Ledger
import Std (List, Text)

def Posting.text (posting: Posting): Text :=
  let amount: Amount := { money = posting.amount, currency = posting.currency }
  "  ${posting.account.text}  ${amount.text}"

def Entry.lines (entry: Entry): List Text := ["${entry.date.text} ${entry.description}", ..entry.postings.map .text, ""]

def printed (declared: List Account) (entries: List Entry): List Text :=
  [..declared.sortOn (.path.reverse) |> .map (account => "account ${account.text}"), "", ..entries.flatMap .lines]
