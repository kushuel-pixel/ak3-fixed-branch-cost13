import AK3FactorDfaFirst
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem firstShard05 : slice0 5 = true := by decide +kernel
#print axioms firstShard05
end AK3.FactorLower.Shortlist
