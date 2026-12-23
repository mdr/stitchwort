# diff.sh COMPILER FROM TO: each seed's program on the machine and natively; every 12th also built with --optimize
L=/private/tmp/claude-550/s/318779087158/scratchpad
R=$L/review-7644
cd $R/r
i=$2
while [ $i -le $3 ]; do
  python3 $R/rand.py $i > r$i.sw
  zsh $L/capped-ns.sh 2000 60 $R/r/m$i.out $1 run --machine r$i.sw > $R/r/m$i.st
  STITCHWORT_NATIVE_SIZES=1 zsh $L/capped-ns.sh 2000 60 $R/r/n$i.out $1 run --native --cache-dir $R/r/cache r$i.sw > $R/r/n$i.st
  kept=$(grep -c "size: Main.*file=true" n$i.out)
  grep -v "^size: " n$i.out > n$i.txt
  if cmp -s m$i.out n$i.txt; then res=same; else res=DIFFER; fi
  opt=
  if [ $((i % 12)) -eq 0 ]; then
    zsh $L/capped-ns.sh 2000 100 $R/r/ob$i.out $1 build --optimize --cache-dir $R/r/cache r$i.sw -o $R/r/o$i.exe > $R/r/ob$i.st
    zsh $L/capped-ns.sh 2000 60 $R/r/o$i.out $R/r/o$i.exe > $R/r/o$i.st
    if cmp -s m$i.out o$i.out; then opt="opt same $(cat ob$i.st)"; else opt="opt DIFFER $(cat ob$i.st)"; fi
  fi
  echo "$i $res files=$kept $(head -c 40 m$i.out | tr '\n' ' ') | m: $(cat m$i.st) | n: $(cat n$i.st) $opt"
  i=$((i + 1))
done
echo DONE
