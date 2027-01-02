# Run in docs/reviews/SW-9442-build.
S=../../../target/release/stitchwort
# refused: `∉` takes ?m for a list before `Map.get ?m` is read
$S search '?k ∉ ?m → Map.get ?m ?k = None' --theorems
# finds only getEmpty; Map.getNoneOfNotMem says it with ∉
$S search 'Map.contains ?m ?k = False → Map.get ?m ?k = None' --theorems
# finds it
$S search '?k ∉ (?m: Map _ _) → Map.get ?m ?k = None' --theorems
# List.findNoneFails isn't in the first 8 of 63
$S search 'List.find ?xs ?p = None → _' --theorems --limit 8
