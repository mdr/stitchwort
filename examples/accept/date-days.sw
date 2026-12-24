-- Days of the calendar (std/Date): counting to one, the day of the week and
-- leap years. `Date.of` takes only days that exist, so 30 February doesn't
-- compile.
import Std (Date, IO, Int, List, Text)

type Person = { name: Text, born: Date }

-- The next birthday from `today` on. Someone born on 29 February has theirs
-- on 1 March in a year without one.
def Person.nextBirthday (person: Person) (today: Date): Date :=
  let birthday := (year: Int) =>
    Date.ofCivil year person.born.month person.born.day |> .getOr (Date.ofCivil year 3 1 |> .getOr today)
  let thisYear := birthday today.year
  if today ≤ thisYear then thisYear else birthday (today.year + 1)

def ada: Person := { name = "Ada", born = Date.of 1815 12 10 }

def rossini: Person := { name = "Rossini", born = Date.of 1792 2 29 }

def christmasEve: Date := Date.of 2026 12 24

test "a birthday just past is next year's" := ada.nextBirthday christmasEve == Date.of 2027 12 10

test "born on 29 February" :=
  [christmasEve, Date.of 2028 1 1].map (rossini.nextBirthday) == [Date.of 2027 3 1, Date.of 2028 2 29]

-- A date written out is worked out by the checker, so facts about it are proved by computing.
theorem adaWasBornOnASunday: ada.born.weekday = Date.Weekday.Sunday := byComputing

-- True of every date, not only the ones a test tries.
theorem weekLater ∀ (date: Date): (date.addDays 7).weekday = date.weekday := Date.weekdayRepeats date 1

def countdown (person: Person): Text :=
  let birthday := person.nextBirthday christmasEve
  "${person.name}: ${christmasEve.daysUntil birthday} days until ${birthday}, a ${birthday.weekday}"

def main(): {IO} () := [ada, rossini].forEach (person => IO.print (countdown person))
