--| What can be asked of a statement's text. Outside `Today.Sql` on purpose:
--| an abstract type's home seals its functions, and the compiler has to
--| compute these on the text a program writes.
namespace Today.SqlText

import Std (List, Nat, Text)

--| The places a text has for values: its `?`s.
def places (sql: Text): Nat := (sql.split '?').toList.length - 1

--| What the library can say about a statement's text without a database:
--| one statement (no `;`), quotes closed, and no `$1` written by hand.
def fine (sql: Text): Bool := ¬sql.contains ";" ∧ sql.count (c => c == '\'') % 2 == 0 ∧ ¬sql.contains "$"
