import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard24 : slice1 24 = true := by decide +kernel
#print axioms secondShard24
end AK3.FactorLower.Shortlist
