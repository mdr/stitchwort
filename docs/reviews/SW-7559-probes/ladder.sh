#!/bin/zsh
# least of 5 runs of each step, instructions and cycles, with the start-up (an input of 1 to 3) taken off
P=${OUT:?}; B=${0:A:h}/../../../bench/compare/lean/.lake/build/bin
r(){ local x=$1 a=$2 i=9e18 c=9e18; for k in 1 2 3 4 5; do /usr/bin/time -l $x $a 2>&1 >/dev/null | awk '/instructions ret/{i=$1}/cycles el/{c=$1}END{print i,c}' | read ii cc; (( ii < i )) && i=$ii; (( cc < c )) && c=$cc; done; echo $i $c; }
s(){ local n=$1 x=$2 big=$3 small=$4; echo $n $(r $x $big) $(r $x $small) | awk '{printf "%-28s %8.4f G instr %8.4f G cycles\n",$1,($2-$4)/1e9,($3-$5)/1e9}'; }
s nbody-lean $B/n_body 200000 1
for v in v/n-body v/n-body.fl v/n-body.trap v/n-map v/n-map.fl v/n-struct.fl v/n-struct.trap v/n-struct.kinds; do s $v $P/$v 200000 1; done
s fannkuch-lean $B/fannkuch 9 3
for v in v/fannkuch v/f-swap v/f-copy v/f-both v/f-both.ceil; do s $v $P/$v 9 3; done
s collatz-lean $B/collatz 600000 3
for v in v/collatz v/c-loop v/c-loop.jt100 v/c-loop.ceil; do s $v $P/$v 600000 3; done
s spectral-lean $B/spectral_norm 400 2
for v in v/spectral-norm v/spectral-norm.fl; do s $v $P/$v 400 2; done
echo LADDER-DONE
