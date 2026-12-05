# NonEmptyList vs List: lemma gaps (SW-6019)

Legend: have = direct lemma on NonEmptyList before this lane; ADDED = this lane; GAP = still missing.
Every function also has a `...ToList` bridge (132 occurrences; context only).

| Area | List has | NonEmptyList |
|---|---|---|
| length | lengthMap, lengthAppend, lengthReverse, lengthFilter(Le), lengthZipWith, lengthFlatMap, lengthSort | have lengthMap, lengthFlatten, sortLength, lengthPos; ADDED lengthAppend, lengthAppendList, lengthReverse(Onto), lengthZipWith, lengthFilterLe; GAP lengthZip (min), lengthTake/Drop, lengthWithIndex, lengthDedupAdjacent |
| membership | memMap, memAppend, memReverse, memFilter(+Intro), memFlatMap, memZip, memOfAll | have head/tail/last/map/max/min Mem; ADDED memAppend, memAppendList, memReverse(Onto), memFilter(+Intro), memMapElim; GAP (was: memFlatten, memZip, memSort, now present); ADDED (SW-6105) memTake, memDrop, memWithIndex |
| map | mapMap, mapAppend, mapReverse, mapCongMem, mapId, mapZipWith | have lengthMap, getMap, mapMem; ADDED mapMap, mapAppend, mapReverse(Onto), mapCongMem (must live beside `map`); ADDED (SW-6105) mapId, mapZipWith; GAP mapWithIndex lemmas, mapFlatten |
| append | assoc (appendAssoc), appendNil, reverseAppend, anyAppend, allAppend, countAppend, sumByAppend, foldLeftAppend, getAppend, headAppend | ADDED sumByAppend, foldLeftAppend, mapAppend, lengthAppend, memAppend; ADDED (SW-6105) maximumAppend, minimumAppend; GAP appendAssoc, reverseAppend |
| reverse | reverseReverse, reverseAppend, lengthReverse, memReverse, mapReverse, sumByReverse, allReverse | ADDED lengthReverse, memReverse, mapReverse, sumByReverse; GAP reverseReverse, head/last duality (reverse.head = last), anyReverse/allReverse, reverseAppend |
| folds | foldLeftAppend, foldLeftMap, foldLeftCongMem, foldRight lemmas, sumByCons/From/Append/Reverse/Map | have reduceFoldLeft, sumByCongMem; ADDED foldLeftHead, foldLeftMap, foldLeftAppend, sumByHead, sumByAppend, sumByMap, sumByReverse; GAP foldLeftCongMem, foldRight lemmas, sumBy of flatten, sumLe(member) |
| any/all <-> mem | allMember, anyOfMem, allOfMem, anyMap, allMap, anyAppend, anyFilter | have anyCons, allCons; ADDED allMember, anyOfMem, allOfMem, anyMap; GAP anyMember (any -> exists), allMap, anyFilter, any/all of append/reverse; (`∀ (x ∈ xs)` for NonEmptyList is SW-6018) |
| count/filter | countAppend, countFilter, filterFilter, filterAppend, filterAll, filterCongMem | GAP all (count/filter lemmas) |
| zip | zipWith lemmas (lengthZipWith, getZip, mapZipWith) | ADDED lengthZipWith; GAP getZip, zip of map, memZip |
| sort | sortSorted, sortPerm, sortLength, permutation lemmas | have sortSorted, sortPerm, sortLength; GAP memSort, sortSingleton |
| index (get/getOr) | getAppend, getMap, getOr lemmas | have getMap, getSomeLt, getOrOfGet, getOfGetOr, getOrMap(Lt); GAP getAppend, getReverse |
| maximum/minimum | maximumMem/Le, minimumMem/Le, maximumAllEqual | have maximum/minimum Mem/Le and Of-variants; GAP maximumAppend, maximumMap, maxBy/minBy Mem/Le lemmas (only bridges maxByToList) |
| flatten/flatMap | flatMapAppend, lengthFlatMap, memFlatMap, anyFlatMap | have flattenToList, lengthFlatten, flattenTimeAtMost (AoC session); GAP memFlatten, sumByFlatten, flatMap lemmas other than bridge |
| Time (`.time`) | mapTimeIs, appendTimeIs, lengthTimeIs, filterTimeIs, foldLeftTimeAtMost, sumByTimeIs/AtMost, countTimeAtMost, findTimeAtMost, mapTimeBound | have mapTimeIs, lengthTimeIs, toListTimeIs, sumByTimeIs, flattenTimeAtMost, flatMapToListTimeAtMost; ADDED appendTimeIs, appendListTimeIs, filterTimeIs, foldLeftTimeAtMost, countTimeAtMost, sumByTimeAtMost, reverseOntoTimeIs, reverseTimeIs; ADDED (SW-6105) sortByTimeIs, sortByTimeAtMost, List.toNonEmptyTimeIs (List has no `sort` time lemma, so none for `sort`); GAP findMapTimeAtMost, zipTime, maximum/minimum time |

## Not done / why
- reverseReverse and reverse/append need a generalised reverseOnto lemma (reverseOnto acc ys vs append); next batch.
- maxBy/minBy and zip membership lemmas: more than a cheap proof.
