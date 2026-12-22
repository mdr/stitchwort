#!/bin/zsh
# count.sh: how often the patterns of natural-code-fast.md §1 occur in ordinary programs.
# Program code only: files under a Proofs, Tests or Spec folder are left out.
cd ${1:-.}
for tree in aoc/src games/rogue tools/fmt; do
  files=("${(@f)$(find $tree -name '*.sw' -not -path '*/Proofs/*' -not -path '*/Tests/*' -not -path '*/Spec/*' -not -name '*Proof*.sw' -not -name '*Lemmas*.sw' -not -name '*Tests*.sw')}")
  n() { cat $files | grep -v '^ *--' | grep -c -E "$1" }
  printf "%-12s files %4d lines %6d\n" $tree ${#files} $(cat $files | wc -l)
  printf "  %-58s %5d\n" "list step fed to another (two of map/filter/... on a line, or |> .step)" $(n '\.(map|filter|filterMap|flatMap|withIndex|zip|reverse|sort|take|drop)\b.*(\.|\|> \.)(map|filter|filterMap|flatMap|sumBy|sum|foldLeft|count|any|all|minBy|maxBy|length|find|toSet|toMap|maximum|minimum)\b|^\s*\|> \.(map|filter|filterMap|flatMap|sumBy|sum|foldLeft|count|any|all|minBy|maxBy|length|find)\b')
  printf "  %-58s %5d\n" "a map or set turned into a list (.toList, .keys, .values)" $(n '\.(toList|keys|values)\b')
  printf "  %-58s %5d\n" "withIndex or zip" $(n '\.(withIndex|zip)\b')
  printf "  %-58s %5d\n" "Map or Set keyed by Position, Point or Nat (in a type)" $(n '(Map|Set) \(?(Position|Point|Nat)\b')
  printf "  %-58s %5d\n" "Map or Set keyed by anything (in a type)" $(n '\b(Map|Set) [A-Z(]')
  printf "  %-58s %5d\n" "Array in a type" $(n '\bArray [A-Z(]')
  printf "  %-58s %5d\n" "fold with a pair or record as its running value" $(n 'fold(Left|Right) \(\(?[^)]*,|fold(Left|Right) \{|mapAccum')
  printf "  %-58s %5d\n" "loop over a function value (iterate, fold, each)" $(n '\b(Nat\.iterate|\.iterate|iterateUntil|foldLeft|foldRight)\b')
  printf "  %-58s %5d\n" "change inside a container (alter, insertWith, insertIn, modify, update)" $(n '\.(alter|insertWith|insertIn|removeIn|modify|update|adjust)\b')
  printf "  %-58s %5d\n" "Graph searches (distances, bfs, reachable, shortest)" $(n '\.(distances|shortestPath|reachable|bfs|distancesWith|search)\b')
  printf "  %-58s %5d\n" "Parse combinator calls" $(n '\bParse\.|many1|sepBy')
done
# Which step feeds which, over the three trees' program code.
files=("${(@f)$(find aoc/src games/rogue tools/fmt -name '*.sw' -not -path '*/Proofs/*' -not -path '*/Tests/*' -not -path '*/Spec/*' -not -name '*Proof*.sw' -not -name '*Lemmas*.sw' -not -name '*Tests*.sw')}")
cat $files | grep -v '^ *--' | grep -v -E '^\s*(theorem|lemma)\b' \
  | grep -o -E '\.(map|filter|filterMap|flatMap|withIndex|zip|reverse|toList|keys|values)\b[^|.]*(\|> )?\.(map|filter|filterMap|flatMap|sumBy|sum|foldLeft|count|any|all|minBy|maxBy|length|find|toSet|toMap|maximum|minimum|sort|reverse|head|contains)\b' \
  | sed -E 's/^\.([A-Za-z]+).*\.([A-Za-z]+)$/\1 > \2/' | sort | uniq -c | sort -nr \
  | awk '{t+=$1; a[NR]=$0; c[NR]=$1} END{for(i=1;i<=12;i++){print a[i]; top+=c[i]}; print "pairs on one line:", t, " distinct:", NR, " in the top 12:", top}'
