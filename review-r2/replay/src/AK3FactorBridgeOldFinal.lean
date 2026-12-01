import AK3FactorBridgeReceiptFinal
import AK3FactorBridgeOldDone0
import AK3FactorBridgeOldDone1
import AK3FactorBridgeOldDone2
import AK3FactorBridgeOldDone3
import AK3FactorBridgeOldDone4
import AK3FactorBridgeOldDone5

namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-- For every archived plan, replay of the legacy ID program gives the same
ordered coefficient IDs as the bridge from the original equation. -/
theorem all_plan_coefficient_programs (k : Nat) (hk : k < 6) :
    newRoots k = oldIds k := by
  apply (all_plan_coefficient_ids k hk).trans
  interval_cases k
  · exact old_match_0.symm
  · exact old_match_1.symm
  · exact old_match_2.symm
  · exact old_match_3.symm
  · exact old_match_4.symm
  · exact old_match_5.symm

#print axioms all_plan_coefficient_programs
end AK3.FactorBridge
