import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard12 : slice1 12 = true := by decide +kernel
#print axioms secondShard12
end AK3.FactorLower.Shortlist
