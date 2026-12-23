#!/bin/zsh
# check.sh STITCHWORT OUT: checks the samples of ../proving-through-handlers.md
# with the compiler STITCHWORT, writing the files it builds and each run's
# output under the folder OUT. The parcel service is not copied here: the
# fragments are checked at the end of its own file.
here=${0:a:h}
repo=${here:h:h:h}
sw=$1
out=$2
mkdir -p $out
export STITCHWORT_JOBS=2

{ cat $repo/docs/proposals/microservices/layered.sw; echo
  cat $repo/docs/proposals/proving-a-service/parcels-proofs.sw; echo
  cat $here/handlers-proofs.sw } > $out/handlers.sw

run() { # run NAME FILE [option]: check FILE, keep the output as OUT/NAME.out
  $sw check --no-cache --color never --std-dir $repo/crates/elab/src/std $3 $2 > $out/$1.out 2>&1
  echo "$1: exit $?"
}

run handlers $out/handlers.sw --timings=all

# What doesn't go through
for name in unknown-caller; do
  { cat $out/handlers.sw; echo; cat $repo/docs/proposals/proving-a-service/stuck/$name.sw } > $out/stuck-$name.sw
  run stuck-$name $out/stuck-$name.sw
done
for name in only-unauthorized rewritten-hypothesis; do
  { cat $out/handlers.sw; echo; cat $here/stuck/$name.sw } > $out/stuck-$name.sw
  run stuck-$name $out/stuck-$name.sw
done

# A bug put back: the parcel stored before the courier is asked
sed 's/^  match Courier.quote (booking.postcode, weight) with$/  let early := Parcels.insert { owner = user, postcode = booking.postcode, weight, pence = 0 }\n  match Courier.quote (booking.postcode, weight) with/' $out/handlers.sw > $out/bug-half-done.sw
if cmp -s $out/handlers.sw $out/bug-half-done.sw; then echo "bug-half-done: the edit changed nothing"; fi
run bug-half-done $out/bug-half-done.sw
sed "s|$out/||g" $out/bug-half-done.out > $here/bug-half-done.out
