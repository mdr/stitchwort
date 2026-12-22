#!/bin/zsh
# count.sh [-i INPUT] [-n RUNS] LABEL COMMAND...: run COMMAND RUNS times (default 3)
# under /usr/bin/time -l (macOS) and print the least user seconds, instructions
# retired and cycles, with the 1-minute load. Instructions barely move with
# load; cycles move a little; seconds a lot.
input=/dev/null; runs=3
while [[ $1 == -* ]]; do
  case $1 in
    -i) input=$2; shift 2;;
    -n) runs=$2; shift 2;;
  esac
done
label=$1; shift
best_u=999999; best_i=0; best_c=0
for run in $(seq $runs); do
  out=$( { /usr/bin/time -l "$@" < $input > /dev/null; } 2>&1 )
  u=$(print -r -- $out | awk '/ real /{print $3}')
  i=$(print -r -- $out | awk '/instructions retired/{print $1}')
  c=$(print -r -- $out | awk '/cycles elapsed/{print $1}')
  if (( c < best_c || best_c == 0 )); then best_u=$u; best_i=$i; best_c=$c; fi
done
load=$(sysctl -n vm.loadavg | awk '{print $2}')
printf "%-28s user %6.2f s  instr %7.2f G  cycles %7.2f G  (load %s)\n" $label $best_u $((best_i/1e9)) $((best_c/1e9)) $load
