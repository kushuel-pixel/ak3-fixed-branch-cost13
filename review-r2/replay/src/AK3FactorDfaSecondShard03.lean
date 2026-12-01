import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard03 : slice1 3 = true := by decide +kernel
#print axioms secondShard03
end AK3.FactorLower.Shortlist
