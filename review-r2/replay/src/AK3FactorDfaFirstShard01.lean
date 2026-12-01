import AK3FactorDfaFirst
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem firstShard01 : slice0 1 = true := by decide +kernel
#print axioms firstShard01
end AK3.FactorLower.Shortlist
