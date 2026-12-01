import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard35 : slice1 35 = true := by decide +kernel
#print axioms secondShard35
end AK3.FactorLower.Shortlist
