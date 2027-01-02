-- A printed event is read back: what each word is made of, then the fields.
namespace Agenda.Spec
import Agenda (..)
import Std (Bool, Char, Date, Eq, Json, List, Nat, NonEmptyList, Option, Result, Text, Void, byDecision)
import Std.Date.Weekday (..)

--| Neither of the two separators.
def Clean (c: Char): Prop := c ≠ ' ' ∧ c ≠ '|'

theorem digitClean ∀ (c: Char) (h: c.isAsciiDigit): Clean c :=
  (same => (rewrite same at h then cases), same => (rewrite same at h then cases))
theorem digitsClean ∀ (cs: List Char) (h: cs.all .isAsciiDigit): List.All Clean cs :=
  List.allOfMem _ _ (c member => digitClean c (List.allMember _ cs h c member))

theorem numberClean ∀ (n: Nat): List.All Clean n.toText.toList :=
  rewrite Char.toTextMap n then digitsClean _ (Json.Reader.allDigits _ (Nat.digitsDigits n))

theorem dateShape ∀ (year month day: Nat)
    (h: year ≤ 9999):
    (Date.civilText year.toInt month day).toList
      = (Date.twoDigits (year / 100) ++ Date.twoDigits (year % 100))
        ++ ['-', ..Date.twoDigits month]
        ++ ['-', ..Date.twoDigits day] :=
  match order: year <= 9999 with | True => byComputing

theorem twoClean ∀ (n: Nat): List.All Clean (Date.twoDigits n) := digitsClean _ (Date.twoDigitsAllDigits n)

theorem dashClean ∀ (n: Nat): List.All Clean ['-', ..Date.twoDigits n] := Both (byDecision, byDecision) (twoClean n)

theorem dateClean ∀ (date: Date) (h: 1 ≤ date.year ∧ date.year ≤ 9999): List.All Clean date.text.toList :=
  match civil: date.civil with
    | (year, month, day) =>
      let (low, high) := h
      let whole: year = year.toNat.toInt := arithmetic
      let small: year.toNat ≤ 9999 := arithmetic
      rewrite whole, dateShape year.toNat month day small then
        List.allAppend _ _ _
          (List.allAppend _ _ _ (List.allAppend _ _ _ (twoClean _) (twoClean _)) (dashClean month))
          (dashClean day)

--| What the printer writes between two separators.
def Word (word: Text): Prop := word ≠ "" ∧ List.All Clean word.toList

theorem numberWord ∀ (n: Nat): Word n.toText := (
  same =>
    let back := Text.toNatToText n
    (rewrite same at back then cases),
  numberClean n
)

theorem dateWord ∀ (date: Date) (h: 1 ≤ date.year ∧ date.year ≤ 9999): Word date.text := (
  same =>
    let back := Date.readText date h
    (rewrite same at back then cases),
  dateClean date h
)

theorem dayWordWord ∀ (day: Date.Weekday): Word (dayWord day) := cases then byDecision

theorem splitBack ∀ (texts: List Text) (separator: Char)
    (some: texts ≠ [])
    (absent: ∀ (text ∈ texts) => separator ∉ text.toList):
    ((Text.join texts separator).split separator).toList = texts :=
  match texts with
    | [first, ..rest] =>
      let back := Text.splitJoin (NonEmptyList.cons first rest) separator absent
      rewrite back
    | [] => (some byComputing).impossible

theorem absentFrom ∀ (c: Char) (chars: List Char) (other: List.All (x => x ≠ c) chars): c ∉ chars := member =>
  List.memOfAll _ chars other c member byComputing

def joined (words: List Text): Text := words.joinWith " "

theorem isFilled ∀ (text: Text) (h: text ≠ ""): (text == "") = False := match same: text == "" with
  | False => byComputing
  | True => (h same.read).impossible

theorem wordsBack ∀ (words: List Text) (some: words ≠ []) (each: List.All Word words): wordsOf (joined words) = words :=
  let split := splitBack words ' ' some (word member =>
    absentFrom ' ' _ (List.allImplies _ _ (c clean => clean.left) _ (List.memOfAll _ _ each word member).right))
  let kept: words.filter (!= "") = words := List.filterAll _ _ (word member =>
    let filled: word ≠ "" := (List.memOfAll _ _ each word member).left
    rewrite isFilled word filled)
  calc wordsOf (joined words)
    _ = ((Text.join words ' ').split ' ').toList.filter (!= "") := rewrite <- Text.joinWithChar words ' '
    _ = words.filter (!= "") := rewrite split
    _ = words := kept

theorem joinedHasNoBar ∀ (words: List Text)
    (each: List.All Word words):
    List.All (c => c ≠ '|') (joined words).toList :=
  match words with
    | [] => ()
    | [word] =>
      rewrite Text.joinWithSingleToList word " " then List.allImplies _ _ (c clean => clean.right) _ each.left.right
    | [word, next, ..rest] =>
      let here := List.allImplies _ (c => c ≠ '|') (c clean => clean.right) _ each.left.right
      let more := joinedHasNoBar [next, ..rest] each.right
      List.allAppend _ word.toList [' ', ..(joined [next, ..rest]).toList] here (Both byDecision more)

--| A field of the line: some words.
def Field (words: List Text): Prop := words ≠ [] ∧ List.All Word words

theorem fieldsBack ∀ (fields: List (List Text))
    (each: List.All Field fields):
    (fields.map joined).map wordsOf = fields :=
  match fields with
    | [] => byComputing
    | [field, ..rest] => rewrite wordsBack field each.left.left each.left.right, fieldsBack rest each.right

theorem numberBack ∀ (n: Nat): numberOf n.toText = Ok n := rewrite Text.toNatToText n

theorem stepBack ∀ (n: Nat) (h: n ≠ 0): stepOf n.toText = Ok n := rewrite numberBack n then cases

theorem dateBack ∀ (date: Date) (h: DateFits date): dateOf date.text = Ok date := rewrite Date.readText date h

theorem eachBack ∀ (print: a → b) (read: b → Result a Text) (xs: List a)
    (each: List.All (x => read (print x) = Ok x) xs):
    Result.traverse (xs.map print) read = Ok xs :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => rewrite Result.traverseCons, each.left, eachBack print read rest each.right

theorem daysBack ∀ (on: List Date.Weekday): Result.traverse (on.map dayWord) weekdayOf = Ok on :=
  eachBack dayWord weekdayOf on (List.allOfMem _ on (day _ => cases day))

theorem datesBack ∀ (dates: List Date)
    (each: List.All DateFits dates):
    Result.traverse (dates.map .text) dateOf = Ok dates :=
  eachBack .text dateOf dates (List.allImplies _ _ dateBack dates each)

theorem ruleBack ∀ (rule: Rule) (h: RuleFits rule): ruleOf rule.fields = Ok rule := match rule with
  | Daily every => rewrite stepBack every h
  | Weekly every [] => (h.right byComputing).impossible
  | Weekly every [day, ..days] => rewrite stepBack every h.left, daysBack [day, ..days]
  | MonthDay every day => rewrite stepBack every h.left, numberBack day then cases
  | MonthWeekday every which weekday => cases which then cases weekday then rewrite stepBack every h

theorem exceptBack ∀ (dates: List Date) (each: List.All DateFits dates): exceptOf (exceptFields dates) = Ok dates :=
  match dates with
    | [] => byComputing
    | [date, ..rest] => datesBack [date, ..rest] each

theorem notRead ∀ (text word: Text) (date: Date)
    (back: Date.read text = Some date)
    (unread: Date.read word = None):
    text ≠ word :=
  same => (rewrite same, unread at back then cases)

theorem oneWordField ∀ (text number: Text) (rest: List (List Text))
    (h: text ≠ "times"):
    [["except", text]] ≠ [[number, "times"], ..rest] :=
  same => h (Option.someInjective (Eq.cong (fields => fields.head.flatMap (field => List.get field 1)) same))

theorem moreWordsField ∀ (one two number: Text) (words: List Text) (rest: List (List Text)):
    [["except", one, two, ..words]] ≠ [[number, "times"], ..rest] :=
  cases

--| `except` and one word can't be taken for a number of times.
theorem exceptIsNotTimes ∀ (dates: List Date)
    (each: List.All DateFits dates)
    (number: Text) (rest: List (List Text)):
    exceptFields dates ≠ [[number, "times"], ..rest] :=
  match dates with
    | [] => cases
    | [date] =>
      oneWordField date.text number rest (notRead date.text "times" date (Date.readText date each.left) byComputing)
    | [date, next, ..others] => moreWordsField date.text next.text number (others.map .text) rest

theorem numberIsNot ∀ (n: Nat) (word: Text) (unread: word.toNat = None): n.toText ≠ word := same =>
  let back := Text.toNatToText n
  (rewrite same, unread at back then cases)

theorem repetitionBack ∀ (repetition: Repetition)
    (h: RepetitionFits repetition):
    repetitionOf repetition.fields = Ok (Some repetition) :=
  match repetition with
    | { rule, ending = Forever, except } =>
      repetitionOf.eq2.continues.alt3.continues _ _ rule
        (ruleBack rule h.left)
        (day rest => cases except)
        (exceptIsNotTimes except h.right.right)
        except
        (exceptBack except h.right.right)
    | { rule, ending = Until last, except } =>
      repetitionOf.eq2.continues.alt1.continues.continues _ _ rule
        (ruleBack rule h.left) _ _
        byComputing
        last
        (dateBack last h.right.left)
        except
        (exceptBack except h.right.right)
    | { rule, ending = Times count, except } =>
      repetitionOf.eq2.continues.alt2.continues.continues _ _ rule
        (ruleBack rule h.left) _ _
        byComputing
        (numberIsNot count "until" byComputing)
        count
        (numberBack count)
        except
        (exceptBack except h.right.right)

theorem wordsOfDays ∀ (on: List Date.Weekday): List.All Word (on.map dayWord) := match on with
  | [] => ()
  | [day, ..rest] => Both (dayWordWord day) (wordsOfDays rest)

theorem wordsOfDates ∀ (dates: List Date) (each: List.All DateFits dates): List.All Word (dates.map .text) :=
  match dates with
    | [] => ()
    | [date, ..rest] => Both (dateWord date each.left) (wordsOfDates rest each.right)

theorem ruleFields ∀ (rule: Rule): Field rule.fields := match rule with
  | Daily every => (cases, byDecision, numberWord every, byDecision, ())
  | Weekly every on => (cases, byDecision, numberWord every, byDecision, byDecision, wordsOfDays on)
  | MonthDay every day => (cases, byDecision, numberWord every, byDecision, byDecision, byDecision, numberWord day, ())
  | MonthWeekday every which weekday => (
    cases,
    byDecision,
    numberWord every,
    byDecision,
    byDecision,
    (cases which then byDecision),
    dayWordWord weekday,
    ()
  )

theorem exceptIsFields ∀ (dates: List Date) (each: List.All DateFits dates): List.All Field (exceptFields dates) :=
  match dates with
    | [] => ()
    | [date, ..rest] => Both (cases, byDecision, wordsOfDates [date, ..rest] each) ()

theorem repetitionFields ∀ (repetition: Repetition) (h: RepetitionFits repetition): List.All Field repetition.fields :=
  match repetition with
    | { rule, ending = Forever, except } => Both (ruleFields rule) (exceptIsFields except h.right.right)
    | { rule, ending = Until last, except } =>
      Both
        (ruleFields rule)
        (Both (cases, byDecision, dateWord last h.right.left, ()) (exceptIsFields except h.right.right))
    | { rule, ending = Times count, except } =>
      Both (ruleFields rule) (Both (cases, numberWord count, byDecision, ()) (exceptIsFields except h.right.right))

theorem eventFields ∀ (event: Event) (h: EventFits event): List.All Field event.fields :=
  let time: Field [event.time.start.toText, "to", event.time.stop.toText] :=
    (cases, numberWord event.time.start, byDecision, numberWord event.time.stop, ())
  let first: Field [event.first.text] := (cases, dateWord event.first h.right.left, ())
  let (_, _, _, repeats) := h
  match event with
    | { title, first = date, time = hours, repeats = None } => Both first (Both time ())
    | { title, first = date, time = hours, repeats = Some repetition } =>
      Both first (Both time (repetitionFields repetition repeats))

theorem splitLine ∀ (event: Event)
    (h: EventFits event):
    (event.line.split '|').toList = [event.title, ..event.fields.map joined] :=
  let fields := eventFields event h
  let back := splitBack [event.title, ..event.fields.map joined] '|' cases (text member =>
    match member with
      | Inl same => rewrite <- same then h.left.right.right
      | Inr other =>
        let (words, inFields, made) := (List.memMap [f := joined] [xs := event.fields]).forward other
        rewrite <- made then absentFrom '|' _ (joinedHasNoBar words (List.memOfAll _ _ fields words inFields).right))
  let line: event.line = Text.join [event.title, ..event.fields.map joined] '|' := Text.joinWithChar _ '|'
  rewrite line then back

theorem timeBack ∀ (time: Interval)
    (h: time.start ≤ time.stop ∧ time.start ≤ 1440 ∧ time.stop ≤ time.start + 1440):
    timeOf [time.start.toText, "to", time.stop.toText] = Ok time :=
  timeOf.eq1.continues.continues.ifFalse.ifFalse.ifFalse _ _ time.start
    (numberBack time.start)
    time.stop
    (numberBack time.stop)
    arithmetic
    arithmetic
    arithmetic

theorem repeatsBack ∀ (repeats: Option Repetition)
    (h: match repeats with
      | None => Unit
      | Some repetition => RepetitionFits repetition):
    repetitionOf
      (((match repeats with
        | None => []
        | Some repetition => repetition.fields).map joined).map wordsOf)
      = Ok repeats :=
  match repeats with
    | None => byComputing
    | Some repetition =>
      rewrite fieldsBack repetition.fields (repetitionFields repetition h) then repetitionBack repetition h

theorem eventBack ∀ (event: Event) (h: EventFits event): Event.read event.line = Ok event :=
  let (title, date, times, more) := h
  let day: wordsOf (joined [event.first.text]) = [event.first.text] := wordsBack _ cases (dateWord event.first date, ())
  let time: timeOf (wordsOf (joined [event.time.start.toText, "to", event.time.stop.toText])) = Ok event.time :=
    rewrite wordsBack [event.time.start.toText, "to", event.time.stop.toText] cases (
          numberWord event.time.start,
          byDecision,
          numberWord event.time.stop,
          ()
        ) then
      timeBack event.time times
  let repeats: repetitionOf ((event.fields.drop 2).map joined |> .map wordsOf) = Ok event.repeats :=
    repeatsBack event.repeats more
  rewrite splitLine event h then
    calc eventOf [event.title, ..event.fields.map joined]
      _ = Ok { event | title = event.title.trim } :=
        eventOf.eq1.ifFalse.continues.continues.continues _ _ _ _
          (rewrite title.left then isFilled event.title title.right.left)
          event.first
          (rewrite day then dateBack event.first date)
          event.time
          time
          event.repeats
          repeats
      _ = Ok event := rewrite title.left
