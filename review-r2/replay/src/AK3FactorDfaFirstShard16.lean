import AK3FactorDfaFirst
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem firstShard16 : slice0 16 = true := by decide +kernel
#print axioms firstShard16
end AK3.FactorLower.Shortlist
