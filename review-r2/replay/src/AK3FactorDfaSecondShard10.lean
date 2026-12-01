import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard10 : slice1 10 = true := by decide +kernel
#print axioms secondShard10
end AK3.FactorLower.Shortlist
