import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard23 : slice1 23 = true := by decide +kernel
#print axioms secondShard23
end AK3.FactorLower.Shortlist
