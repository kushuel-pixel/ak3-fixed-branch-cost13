import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard32 : slice1 32 = true := by decide +kernel
#print axioms secondShard32
end AK3.FactorLower.Shortlist
