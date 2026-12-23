#!/bin/zsh
# check.sh STITCHWORT OUT [NAME]: checks the samples and re-runs the bugs and the
# changes of ../proving-a-service.md with the compiler STITCHWORT, writing
# the files it builds and each run's output under the folder OUT, and what
# the compiler says of each bug in bugs/ here. With NAME,
# only the bug or change of that name is run.
#
# The two services are not copied here: each proof fragment is checked at
# the end of the service's own file, as it is in the repository.
here=${0:a:h}
repo=${here:h:h:h}
sw=$1
out=$2
only=$3
mkdir -p $out
export STITCHWORT_JOBS=2

{ cat $repo/docs/proposals/microservices/layered.sw; echo; cat $here/parcels-proofs.sw } > $out/parcels.sw
{ cat $repo/examples/accept/json-quote-service.sw; echo; cat $here/quote-proofs.sw } > $out/quote.sw
cp $here/parcels-next.sw $out/next.sw

run() { # run NAME FILE [mode]: check FILE, keep the output as OUT/NAME.out
  $sw check --no-cache --color never --std-dir $repo/crates/elab/src/std $3 $2 > $out/$1.out 2>&1
  echo "$1: exit $?"
}

if [ -z "$only" ]; then
  run parcels $out/parcels.sw --timings=all
  run quote $out/quote.sw --timings=all
  run next $out/next.sw --timings=all
fi

bug() { # bug NAME BASE SED: the edit SED made to OUT/BASE.sw, checked, then searched for counterexamples, then its tests run
  if [ -n "$only" ] && [ "$1" != "$only" ]; then return; fi
  sed "$3" $out/$2.sw > $out/bug-$1.sw
  if cmp -s $out/$2.sw $out/bug-$1.sw; then echo "bug-$1: the edit changed nothing"; return; fi
  run bug-$1 $out/bug-$1.sw
  sed "s|$out/||g" $out/bug-$1.out > $here/bugs/$1.out
  $sw check --no-cache --color never --std-dir $repo/crates/elab/src/std --counterexamples $out/bug-$1.sw 2>&1 | grep '✗\|^searched' > $out/bug-$1.search.out
  $sw test --no-cache --std-dir $repo/crates/elab/src/std $out/bug-$1.sw > $out/bug-$1.test.out 2>&1
  echo "bug-$1: $(grep 'test(s)' $out/bug-$1.test.out)"
}

# The bugs put back
bug owner parcels 's/^  if parcel.owner == user then parcel else throw (NoSuchParcel id)$/  parcel/'
bug route parcels 's/^    | _ => throw notFound$/    | (Get, ["parcels"]) => { status = 200, body = JNull }\n    | _ => throw notFound/'
bug band next 's/^  else if grams ≤ 20000 then 1100$/  else if grams ≤ 20000 then 500/'
bug status next 's/^  | (Collected, Deliver) => Some Delivered$/  | (Collected, Deliver) => Some Delivered\n  | (Delivered, Cancel) => Some Cancelled/'
bug voucher next 's/let discount := Nat.min voucher (Line.total lines)/let discount := voucher/'
bug pennies next 's|^  . Succ more => List.replicate more (pence / parts) ++ .*$|  \| Succ more => List.replicate parts (pence / parts)|'
bug retry next 's/answered = \[(key, id), ..store.answered\] }, id)/answered = store.answered }, id)/'
bug quote quote 's/SafeNat.ofNat (500 + request.grams.value)/SafeNat.ofNat (50 + request.grams.value)/'

# Likely changes: what else has to be touched
change() { # change NAME BASE SED
  if [ -n "$only" ] && [ "$1" != "$only" ]; then return; fi
  sed "$3" $out/$2.sw > $out/change-$1.sw
  if cmp -s $out/$2.sw $out/change-$1.sw; then echo "change-$1: the edit changed nothing"; return; fi
  run change-$1 $out/change-$1.sw
}
change band next 's/^  else if grams ≤ 20000 then 1100$/  else if grams ≤ 10000 then 900\n  else if grams ≤ 20000 then 1100/'
change status next 's/^type Status = | Booked | Collected | Delivered | Cancelled$/type Status = | Booked | Collected | Delivered | Cancelled | Returned/; s/^type Event = | Collect | Deliver | Cancel$/type Event = | Collect | Deliver | Cancel | Return/; s/^  | (Collected, Deliver) => Some Delivered$/  | (Collected, Deliver) => Some Delivered\n  | (Delivered, Return) => Some Returned/'
# the same with the arm the compiler asks for, then with `finished` restated
change status-ranked next 's/^type Status = | Booked | Collected | Delivered | Cancelled$/type Status = | Booked | Collected | Delivered | Cancelled | Returned/; s/^type Event = | Collect | Deliver | Cancel$/type Event = | Collect | Deliver | Cancel | Return/; s/^  | (Collected, Deliver) => Some Delivered$/  | (Collected, Deliver) => Some Delivered\n  | (Delivered, Return) => Some Returned/; s/^  | Cancelled => 2$/  | Cancelled => 2\n  | Returned => 3/'
change status-restated next 's/^type Status = | Booked | Collected | Delivered | Cancelled$/type Status = | Booked | Collected | Delivered | Cancelled | Returned/; s/^type Event = | Collect | Deliver | Cancel$/type Event = | Collect | Deliver | Cancel | Return/; s/^  | (Collected, Deliver) => Some Delivered$/  | (Collected, Deliver) => Some Delivered\n  | (Delivered, Return) => Some Returned/; s/^  | Cancelled => 2$/  | Cancelled => 2\n  | Returned => 3/; s/(done: status.rank = 2): status.after event = None/(done: 2 ≤ status.rank) (kept: status ≠ Delivered): status.after event = None/'
change field parcels 's/^type Parcel = { owner: UserId, postcode: Text, weight: Weight, pence: Nat }$/type Parcel = { owner: UserId, postcode: Text, weight: Weight, pence: Nat, fragile: Bool }/; s/postcode = booking.postcode, weight, pence }/postcode = booking.postcode, weight, pence, fragile = False }/'
change route parcels 's/^    | _ => throw notFound$/    | (Get, ["parcels", id, "label"]) => ParcelController.show tokens id request\n    | _ => throw notFound/'
# the same with the proof's arm for the new route
change route-proved parcels 's/^    | _ => throw notFound$/    | (Get, ["parcels", id, "label"]) => ParcelController.show tokens id request\n    | _ => throw notFound/; s/^    | Get, \["parcels", id\] => Inl (rewrite stranger)$/    | Get, ["parcels", id] => Inl (rewrite stranger)\n    | Get, ["parcels", id, "label"] => Inl (rewrite stranger)/'
change stuck parcels '$r '$here/stuck/unknown-caller.sw
run stuck-cases $here/stuck/cases-dependent-if.sw
