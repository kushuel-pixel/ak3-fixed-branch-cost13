import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail26_0 : third [1, -6, 1, -6, 1, 1, -6, 1, 6, 6] 16 = true ∧ (fourth [1, -6, 1, -6, 1, 1, -6, 1, 6, 6] 16 && fifth [1, -6, 1, -6, 1, 1, -6, 1, 6, 6] 16) = false := by decide +kernel
#print axioms tail26_0
theorem tail26_1 : third [-6, -6, 1, 6, 1, 6, 6, 1, 6, 6] 4 = true ∧ (fourth [-6, -6, 1, 6, 1, 6, 6, 1, 6, 6] 4 && fifth [-6, -6, 1, 6, 1, 6, 6, 1, 6, 6] 4) = false := by decide +kernel
#print axioms tail26_1
theorem tail26_2 : third [-1, -1, -6, 1, 1, 6, 1, 6, 6, 6] 10 = true ∧ (fourth [-1, -1, -6, 1, 1, 6, 1, 6, 6, 6] 10 && fifth [-1, -1, -6, 1, 1, 6, 1, 6, 6, 6] 10) = false := by decide +kernel
#print axioms tail26_2
theorem tail26_3 : third [-6, 1, 6, 6, 6, 1, 6, 6, 6, 6] 10 = true ∧ (fourth [-6, 1, 6, 6, 6, 1, 6, 6, 6, 6] 10 && fifth [-6, 1, 6, 6, 6, 1, 6, 6, 6, 6] 10) = false := by decide +kernel
#print axioms tail26_3
end AK3.FactorLower.Shortlist
