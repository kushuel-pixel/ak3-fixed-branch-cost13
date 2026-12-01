import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard02 : slice1 2 = true := by decide +kernel
#print axioms secondShard02
end AK3.FactorLower.Shortlist
