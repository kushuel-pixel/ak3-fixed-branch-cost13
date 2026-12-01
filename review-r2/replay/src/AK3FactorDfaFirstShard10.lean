import AK3FactorDfaFirst
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem firstShard10 : slice0 10 = true := by decide +kernel
#print axioms firstShard10
end AK3.FactorLower.Shortlist
