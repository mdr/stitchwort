#!/bin/zsh
# list-cost.sh: builds list-cost.sw and prints each variant's instructions an element
# (20 runs of a million), with "none" (set-up only) taken off. S as for m.sh.
S=${S:?a scratch folder}; here=${0:a:h}
export STITCHWORT_RUNTIME=$S/libstitchwort_standalone.a
STITCHWORT_JOBS=2 nice -n 19 $S/stitchwort build --native $here/list-cost.sw -o $S/exe-list-cost || exit 1
count() { nice -n 19 /usr/bin/time -l $S/exe-list-cost $1 2>&1 >$S/out-$1.txt | awk '/instructions retired/{print $1}' }
base=$(count none)
for v in walk sumBy map-sum map-map-fused map-map-sum filter-fused filter-sum own-fused own fresh-fused fresh-map-sum map-fold tolist-fold; do
  printf "%-16s %6.1f an element   prints %s\n" $v $(( ($(count $v) - base) / 2e7 )) "$(cat $S/out-$v.txt)"
done
