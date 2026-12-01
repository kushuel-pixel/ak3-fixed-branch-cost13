import AK3FactorBridgeOldPermReplay
namespace AK3.FactorBridge
set_option maxRecDepth 36000
set_option maxHeartbeats 5000000

private theorem literal_0 : literalGatesOK (oldCode 0).1 = true := by decide +kernel
private theorem literal_1 : literalGatesOK (oldCode 1).1 = true := by decide +kernel
private theorem literal_2 : literalGatesOK (oldCode 2).1 = true := by decide +kernel
private theorem literal_3 : literalGatesOK (oldCode 3).1 = true := by decide +kernel
private theorem literal_4 : literalGatesOK (oldCode 4).1 = true := by decide +kernel
private theorem literal_5 : literalGatesOK (oldCode 5).1 = true := by decide +kernel

/-- For an arbitrary interpretation of the two input-dependent leaf forms,
all six legacy programs compute the permutations designated by the new register IDs. -/
theorem all_legacy_permutations (env : LeafEnv) (k : Nat) (hk : k < 6) :
    legacyPermTerms env (oldCode k).1 (oldCode k).2.1 = evalPairs env (newRoots k) := by
  interval_cases k
  · exact legacy_perm env 0 (by decide) (by decide +kernel) literal_0 old_checked_0
  · exact legacy_perm env 1 (by decide) (by decide +kernel) literal_1 old_checked_1
  · exact legacy_perm env 2 (by decide) (by decide +kernel) literal_2 old_checked_2
  · exact legacy_perm env 3 (by decide) (by decide +kernel) literal_3 old_checked_3
  · exact legacy_perm env 4 (by decide) (by decide +kernel) literal_4 old_checked_4
  · exact legacy_perm env 5 (by decide) (by decide +kernel) literal_5 old_checked_5

#print axioms all_legacy_permutations
end AK3.FactorBridge
