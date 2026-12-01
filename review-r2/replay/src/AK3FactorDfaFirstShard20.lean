import AK3FactorDfaFirst
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem firstShard20 : slice0 20 = true := by decide +kernel
#print axioms firstShard20
end AK3.FactorLower.Shortlist
