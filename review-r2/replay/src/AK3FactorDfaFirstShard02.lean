import AK3FactorDfaFirst
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem firstShard02 : slice0 2 = true := by decide +kernel
#print axioms firstShard02
end AK3.FactorLower.Shortlist
