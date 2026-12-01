import AK3FactorDfaFirst
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem firstShard03 : slice0 3 = true := by decide +kernel
#print axioms firstShard03
end AK3.FactorLower.Shortlist
