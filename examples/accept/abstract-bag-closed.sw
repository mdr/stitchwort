-- Outside `Std.Bag`, `Bag`'s functions compute on values with no variables
-- in them (D3868), including equations whose sides are bags or maps: a
-- bag's proof field is compared as any proof is (two proofs of one
-- proposition are equal), and a map's quotient by its representative.
import Std (Bag, Map, Nat)

theorem drained: [7].toBag.take 7 = (Bag.empty: Bag Nat) := byComputing
theorem added: [3, 1].toBag = (Bag.empty.add 3).add 1 := byComputing
theorem countsAsMap: [1, 3, 3].toBag.toMap = Map.fromList [(1, 1), (3, 2)] := byComputing
