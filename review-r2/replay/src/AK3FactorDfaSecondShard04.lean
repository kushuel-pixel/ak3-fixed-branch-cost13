import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard04 : slice1 4 = true := by decide +kernel
#print axioms secondShard04
end AK3.FactorLower.Shortlist
