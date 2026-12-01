import AK3FactorDfaSecond
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem secondShard60 : slice1 60 = true := by decide +kernel
#print axioms secondShard60
end AK3.FactorLower.Shortlist
