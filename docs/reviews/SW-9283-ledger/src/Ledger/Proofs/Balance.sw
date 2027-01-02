-- What the reports promise. Each theorem is about the function that `ledger` runs.
namespace Ledger.Proofs
import Ledger (..)
import Std (Eq, List, Map, Set, Nat, Text, byDecision)

theorem amongReads ∀ (postings: List Posting) (currency: Currency) (posting: Posting)
    (inside: posting ∈ among postings currency):
    posting ∈ postings ∧ posting.currency = currency :=
  let kept := List.memFilterElim postings (.currency == currency) inside
  Both kept.left kept.right.read

--| Postings that balance in each of their own currencies balance in every currency.
theorem balancesInAll ∀ (postings: List Posting) (balanced: isBalanced postings) (currency: Currency):
    total postings currency = Money 0 :=
  match found: among postings currency with
    | [] => byComputing
    | [posting, ..rest] =>
      let inside := amongReads postings currency posting (rewrite found then Inl byComputing)
      let zero := (balanced.read posting inside.left).read
      rewrite inside.right at zero then rewrite <- found then zero

--| Every entry the reader accepts balances in every currency, whatever the files hold.
theorem everyEntryBalances ∀ (files: List (Text, Text)) (entry: Entry)
    (_accepted: entry ∈ (booksOf files).entries) (currency: Currency):
    total entry.postings currency = Money 0 :=
  balancesInAll entry.postings entry.balanced currency

theorem totalAppend ∀ (before after: List Posting) (currency: Currency):
    total (before ++ after) currency = total before currency + total after currency :=
  rewrite List.filterAppend, List.sumByAppend

theorem totalCons ∀ (posting: Posting) (rest: List Posting) (currency: Currency):
    total [posting, ..rest] currency
      = (if posting.currency == currency then posting.amount else Money 0) + total rest currency :=
  match same: posting.currency == currency with
    | True => rewrite List.sumByCons
    | False => arithmetic

--| What a line without an amount adds in one currency.
def restIn (account: Account) (given: List Posting) (currency: Currency): Posting :=
  { account, amount = -total given currency, currency }

theorem restElsewhere ∀ (account: Account) (given: List Posting) (currency: Currency) (currencies: List Currency)
    (missing: currency ∉ currencies):
    total (currencies.map (restIn account given)) currency = Money 0 :=
  match currencies with
    | [] => byComputing
    | [first, ..others] =>
      let ih := restElsewhere account given currency others (later => missing (Inr later))
      let head := totalCons (restIn account given first) (others.map (restIn account given)) currency
      match same: first == currency with
        | True => (missing (Inl same.read)).impossible
        | False => arithmetic [head, ih]

--| It adds what is left in each currency, once.
theorem restIsOnce ∀ (account: Account) (given: List Posting) (currency: Currency)
    (currencies: List Currency) (distinct: currencies.Distinct)
    (covers: currency ∉ currencies → total given currency = Money 0):
    total (currencies.map (restIn account given)) currency = -total given currency :=
  match currencies with
    | [] => arithmetic [covers (none => none)]
    | [first, ..others] =>
      let head := totalCons (restIn account given first) (others.map (restIn account given)) currency
      match same: first == currency with
        | True =>
          let once := restElsewhere account given currency others (rewrite <- same.read then distinct.left)
          arithmetic [head, once, Eq.cong (total given) same.read]
        | False =>
          let ih := restIsOnce account given currency others distinct.right (missing =>
            covers (either =>
              match either with
                | Inl here => (same.read here).impossible
                | Inr later => missing later))
          arithmetic [head, ih]

theorem otherIsNothing ∀ (given: List Posting) (currency: Currency)
    (missing: currency ∉ currenciesOf given):
    total given currency = Money 0 :=
  match found: among given currency with
    | [] => byComputing
    | [posting, ..rest] =>
      let inside := amongReads given currency posting (rewrite found then Inl byComputing)
      let listed :=
        (Set.memToListFromList (given.map .currency) posting.currency).backward
          (List.memMapIntro given posting inside.left .currency)
      rewrite inside.right at listed then (missing listed).impossible

def filledWith (given: List Posting) (draft: Draft): List Posting := match draft.amount with
  | Some amount => [{ account = draft.account, amount = amount.money, currency = amount.currency }]
  | None =>
    currenciesOf given |> .map (currency => { account = draft.account, amount = -total given currency, currency })

theorem fillNone ∀ (drafts: List Draft) (given: List Posting)
    (none: drafts.count (.amount.isNone) = 0):
    drafts.flatMap (filledWith given) = known drafts :=
  match drafts with
    | [] => byComputing
    | [draft, ..more] =>
      rewrite List.countCons at none then
        match draft with
          | { account, amount = Some amount, column } =>
            Eq.cong
              (rest => [{ account, amount = amount.money, currency = amount.currency }, ..rest])
              (fillNone more given (arithmetic [none]))

theorem fillOne ∀ (drafts: List Draft) (given: List Posting)
    (one: drafts.count (.amount.isNone) = 1) (currency: Currency):
    total (drafts.flatMap (filledWith given)) currency = total (known drafts) currency - total given currency :=
  match drafts with
    | [draft, ..more] =>
      rewrite List.countCons at one then
        match draft with
          | { account, amount = Some amount, column } =>
            let posting: Posting := { account, amount = amount.money, currency = amount.currency }
            arithmetic [
              fillOne more given (arithmetic [one]) currency,
              totalAppend [posting] (more.flatMap (filledWith given)) currency,
              totalAppend [posting] (known more) currency
            ]
          | { account, amount = None, column } =>
            let others := fillNone more given (arithmetic [one])
            let left := (currenciesOf given).map (restIn account given)
            let once :=
              restIsOnce account given currency
                (currenciesOf given)
                (Set.toListDistinct _)
                (otherIsNothing given currency)
            let split := totalAppend left (known more) currency
            let shape: total
              (([{ account, amount = None, column }, ..more]: List Draft).flatMap (filledWith given))
              currency
              = total (left ++ more.flatMap (filledWith given)) currency :=
              byComputing
            rewrite shape, others then arithmetic [split, once]

--| An entry with one amount left out always balances, so it is never refused for that.
theorem leftOutBalances ∀ (drafts: List Draft)
    (one: drafts.count (.amount.isNone) = 1) (currency: Currency):
    total (fill drafts) currency = Money 0 :=
  arithmetic [fillOne drafts (known drafts) one currency]

--| `amount` once for each of the paths that `keep` accepts.
def occurs (keep: Path → Bool) (amount: Money): List Path → Money
  | [] => Money 0
  | [path, ..rest] => (if keep path then amount else Money 0) + occurs keep amount rest

def counted (keep: Path → Bool): List Posting → Money
  | [] => Money 0
  | [posting, ..rest] => occurs keep posting.amount posting.account.path.upwards + counted keep rest

--| `measure` adds up the amounts at the paths that `keep` accepts.
def Measures (keep: Path → Bool) (measure: Map Path Money → Money): Prop :=
  ∀ (balances: Map Path Money) (path: Path) (amount: Money) => measure (balances.insertWith path amount (+))
    = (if keep path then amount else Money 0) + measure balances

theorem measurePaths ∀ (keep: Path → Bool) (measure: Map Path Money → Money)
    (adds: Measures keep measure)
    (amount: Money) (paths: List Path) (balances: Map Path Money):
    measure (paths.foldLeft balances (sums path => sums.insertWith path amount (+)))
      = measure balances + occurs keep amount paths :=
  match paths with
    | [] => arithmetic
    | [path, ..rest] =>
      arithmetic [
        measurePaths keep measure adds amount rest (balances.insertWith path amount (+)),
        adds balances path amount
      ]

theorem measurePostings ∀ (keep: Path → Bool) (measure: Map Path Money → Money)
    (adds: Measures keep measure)
    (postings: List Posting) (balances: Map Path Money):
    measure (postings.foldLeft balances addPosting) = measure balances + counted keep postings :=
  match postings with
    | [] => arithmetic
    | [posting, ..rest] =>
      arithmetic [
        measurePostings keep measure adds rest (addPosting balances posting),
        measurePaths keep measure adds posting.amount posting.account.path.upwards balances
      ]

--| The sum of the rows whose path `keep` accepts.
def weigh (keep: Path → Bool) (rows: List (Path, Money)): Money := rows.filter (row => keep row.fst) |> .sumBy .snd

theorem weighCons ∀ (keep: Path → Bool) (path: Path) (amount: Money) (rows: List (Path, Money)):
    weigh keep [(path, amount), ..rows] = (if keep path then amount else Money 0) + weigh keep rows :=
  let kept := (row: (Path, Money)) => keep row.fst
  calc weigh keep [(path, amount), ..rows]
    _ = [(path, amount), ..rows].sumBy (row => if keep row.fst then row.snd else Money 0) :=
      List.sumByFilter [(path, amount), ..rows] .snd kept
    _ = (if keep path then amount else Money 0) + rows.sumBy (row => if keep row.fst then row.snd else Money 0) :=
      List.sumByCons _ _ _
    _ = (if keep path then amount else Money 0) + weigh keep rows := arithmetic [List.sumByFilter rows .snd kept]

theorem weighInsert ∀ (keep: Path → Bool) (path: Path) (amount: Money) (rows: List (Path, Money)):
    weigh keep (Map.Spec.insertWith (+) path amount rows) = (if keep path then amount else Money 0) + weigh keep rows :=
  match induct (Map.Spec.insertWith (+) path amount rows) with
    | eq1 => weighCons keep path amount []
    | eq2Less key value rest isLess => rewrite isLess then weighCons keep path amount [(key, value), ..rest]
    | eq2Equal key value rest isEqual =>
      let same: path = key := Ord.equal path key isEqual
      rewrite isEqual, weighCons, weighCons, same then
        match keep key with
          | True => arithmetic
          | False => arithmetic
    | eq2Greater key value rest isGreater ih => rewrite isGreater, weighCons, weighCons then arithmetic [ih]

theorem weighMeasures ∀ (keep: Path → Bool): Measures keep (balances => weigh keep balances.toList) :=
  balances path amount => rewrite Map.toListInsertWith then weighInsert keep path amount balances.toList

--| What `balance` says of `path`; an account that was never used has nothing.
def balanceAt (balances: Map Path Money) (path: Path): Money := (balances.get path).getOrElse (Money 0)

theorem balanceMeasures ∀ (path: Path): Measures (== path) (balances => balanceAt balances path) :=
  balances other amount =>
    match h: other == path with
      | True =>
        rewrite <- h.read, Map.getInsertWithCombine then
          match balances.get other with
            | None => arithmetic
            | Some old => arithmetic
      | False => rewrite Map.getInsertWithOther _ _ _ _ (same => h.read same.flipped) then arithmetic

--| The amounts posted to exactly this account.
def ownOf (postings: List Posting) (path: Path): Money :=
  postings.sumBy (p => if p.account.path == path then p.amount else Money 0)

--| Whether `child` is directly under `path`.
def isUnder (path child: Path): Bool := match child with
  | [] => False
  | [_, ..parent] => parent == path

theorem upwardsByChild ∀ (path: Path)
    (used: path ≠ [])
    (amount: Money) (from: Path):
    occurs (== path) amount from.upwards
      = (if from == path then amount else Money 0) + occurs (isUnder path) amount from.upwards :=
  match from with
    | [] =>
      match path with
        | [] => (used byComputing).impossible
        | [_, .._] => byComputing
    | [name, ..parent] => arithmetic [upwardsByChild path used amount parent]

theorem countedByChild ∀ (path: Path)
    (used: path ≠ []) (postings: List Posting):
    counted (== path) postings = ownOf postings path + counted (isUnder path) postings :=
  match postings with
    | [] => byComputing
    | [posting, ..rest] =>
      rewrite List.sumByCons then
        arithmetic [countedByChild path used rest, upwardsByChild path used posting.amount posting.account.path]

--| A parent's balance is what was posted to it and the balances of the accounts directly under it.
theorem parentIsSum ∀ (entries: List Entry) (currency: Currency) (path: Path)
    (used: path ≠ []):
    let balances := balancesOf entries currency
    balanceAt balances path
      = ownOf (postingsOf entries currency) path
        + (balances.toList.filter (row => isUnder path row.fst) |> .sumBy .snd) :=
  arithmetic [
    measurePostings (== path) (b => balanceAt b path) (balanceMeasures path) (postingsOf entries currency) Map.empty,
    measurePostings
      (isUnder path)
      (b => weigh (isUnder path) b.toList)
      (weighMeasures (isUnder path))
      (postingsOf entries currency)
      Map.empty,
    countedByChild path used (postingsOf entries currency)
  ]

theorem noTopBelow ∀ (amount: Money) (path: Path)
    (used: path ≠ []):
    occurs (.length == 1) amount path.upwards = amount :=
  match path with
    | [] => (used byComputing).impossible
    | [name] => arithmetic
    | [name, parent, ..rest] => arithmetic [noTopBelow amount [parent, ..rest] byDecision]

theorem countedTops ∀ (postings: List Posting): counted (.length == 1) postings = postings.sumBy .amount :=
  match postings with
    | [] => byComputing
    | [posting, ..rest] =>
      let used: posting.account.path ≠ [] := empty =>
        let named := posting.account.named
        rewrite empty at named then arithmetic [named]
      rewrite List.sumByCons then arithmetic [countedTops rest, noTopBelow posting.amount posting.account.path used]

theorem entriesSumToZero ∀ (entries: List Entry) (currency: Currency):
    (postingsOf entries currency).sumBy .amount = Money 0 :=
  match entries with
    | [] => byComputing
    | [entry, ..rest] =>
      arithmetic [
        List.sumByAppend (among entry.postings currency) (postingsOf rest currency) .amount,
        balancesInAll entry.postings entry.balanced currency,
        entriesSumToZero rest currency
      ]

--| In each currency, the balances of the accounts without a parent, which hold all the others, sum to zero.
theorem balancesSumToZero ∀ (entries: List Entry) (currency: Currency):
    bottomLine (balancesOf entries currency) = Money 0 :=
  arithmetic [
    measurePostings
      (.length == 1)
      (b => weigh (.length == 1) b.toList)
      (weighMeasures (.length == 1))
      (postingsOf entries currency)
      Map.empty,
    countedTops (postingsOf entries currency),
    entriesSumToZero entries currency
  ]
