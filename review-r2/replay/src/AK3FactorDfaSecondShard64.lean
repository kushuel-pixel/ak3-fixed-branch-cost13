import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard64 : slice1 64 = true := by decide +kernel
#print axioms secondShard64
end AK3.FactorLower.Shortlist
