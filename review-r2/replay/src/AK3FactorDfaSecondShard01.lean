import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard01 : slice1 1 = true := by decide +kernel
#print axioms secondShard01
end AK3.FactorLower.Shortlist
