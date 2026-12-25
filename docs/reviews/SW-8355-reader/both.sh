#!/usr/bin/env bash
# both.sh FILE...: each file checked by both binaries; the verdict, and where they differ the messages.
R=${READER:?a scratch folder with the binaries before and new6 and their libraries std-before and std-new}
export STITCHWORT_JOBS=2 STITCHWORT_UNTIMED_COUNTEREXAMPLES=1
mkdir -p $R/out
for f in "$@"; do n=$(basename $f .sw)
 for w in before new; do b=$R/$w; [ $w = new ] && b=$R/new6
  s=$(date +%s.%N)
  timeout ${T:-60} nice -n 15 $b check --std-dir $R/std-$w --cache-dir $R/c-$w $FLAGS $f > $R/out/$n.$w 2>&1; e=$?
  printf '%-22s %-6s exit %s  %.1fs  %s\n' $n $w $e $(awk "BEGIN{print $(date +%s.%N)-$s}") "$(grep -aE "^[0-9]+ error|^ok|passed" $R/out/$n.$w | tail -2 | cut -c1-700 | tr "\n" " ")"
 done; python3 -I $(dirname "$0")/names.py $f $R/out/$n.before $R/out/$n.new
done
