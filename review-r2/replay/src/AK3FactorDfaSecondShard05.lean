import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard05 : slice1 5 = true := by decide +kernel
#print axioms secondShard05
end AK3.FactorLower.Shortlist
