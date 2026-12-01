import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard42 : slice1 42 = true := by decide +kernel
#print axioms secondShard42
end AK3.FactorLower.Shortlist
