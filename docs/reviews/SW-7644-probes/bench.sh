# bench.sh FILE: build FILE natively with base and branch (fresh caches), report build time and memory, then instructions of each run
L=/private/tmp/claude-550/s/318779087158/scratchpad
R=$L/review-7644
for w in m0 new; do
  rm -rf $R/cb-$w
  STITCHWORT_NATIVE_SIZES=1 zsh $L/capped-ns.sh 2000 100 $R/b.log $L/lane-7644/$w/stitchwort build --native --verbose $1 -o $R/b-$w.exe --cache-dir $R/cb-$w
  echo "$w build: $(grep -o 'in [0-9.]* ms' $R/b.log) $(tail -1 $R/b.log) | $(grep -c 'size: Main.*file=true' $R/b.log) Main bodies with a file"
  zsh $L/capped-ns.sh 2000 60 $R/b.run.log /usr/bin/time -l $R/b-$w.exe
  echo "$w run: $(head -c 60 $R/b.run.log | head -1) $(grep 'instructions retired' $R/b.run.log) $(tail -1 $R/b.run.log)"
done
