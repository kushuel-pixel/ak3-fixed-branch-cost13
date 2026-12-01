import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard30 : slice1 30 = true := by decide +kernel
#print axioms secondShard30
end AK3.FactorLower.Shortlist
