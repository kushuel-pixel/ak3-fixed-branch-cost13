import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard25 : slice1 25 = true := by decide +kernel
#print axioms secondShard25
end AK3.FactorLower.Shortlist
