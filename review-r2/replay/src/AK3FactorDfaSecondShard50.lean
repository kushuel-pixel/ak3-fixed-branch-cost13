import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard50 : slice1 50 = true := by decide +kernel
#print axioms secondShard50
end AK3.FactorLower.Shortlist
