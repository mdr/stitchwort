#!/bin/zsh
# probe.sh NAME [CMD]: NAME/v1 and NAME/v2 are whole projects. Checks v1 cold
# into a fresh cache, lays v2 over it, checks warm, then fresh, and compares.
S=/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/SW-7315
SW=$S/sw
N=$1
CMD=${2:-check}
W=$S/work/$N
C=$S/work/$N.cache
rm -rf $W $C
mkdir -p $S/work
cp -R $S/$N/v1 $W
cd $W
export STITCHWORT_JOBS=2 NO_COLOR=1
nice -n 15 $SW $CMD --cache-dir $C > $S/work/$N.cold 2>&1
echo "cold exit $?"
tail -3 $S/work/$N.cold
# lay v2 over: files in v2 replace; a file named *.delete removes its target
(cd $S/$N/v2 && find . -type f) | while read f; do
  case $f in
    *.delete) rm -f $W/${f%.delete} ;;
    *) mkdir -p $W/$(dirname $f); cp $S/$N/v2/$f $W/$f ;;
  esac
done
nice -n 15 $SW $CMD --cache-dir $C > $S/work/$N.warm 2>&1
echo "warm exit $?"
nice -n 15 $SW $CMD --no-cache > $S/work/$N.fresh 2>&1
echo "fresh exit $?"
if [ "$CMD" = check ]; then
  nice -n 15 $SW check --cache-dir $C --verify-cache > $S/work/$N.verify 2>&1
  echo "verify exit $?"
  grep -c 'E-CACHE-STALE' $S/work/$N.verify
fi
if diff $S/work/$N.warm $S/work/$N.fresh > $S/work/$N.diff; then echo SAME; else echo DIFFERENT; head -40 $S/work/$N.diff; fi
echo "--- warm:"; head -25 $S/work/$N.warm
echo DONE
