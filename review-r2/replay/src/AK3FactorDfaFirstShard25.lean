import AK3FactorDfaFirst
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem firstShard25 : slice0 25 = true := by decide +kernel
#print axioms firstShard25
end AK3.FactorLower.Shortlist
