import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail15_0 : third [1, 6, -1, -6, -1, 6, 6, 6, -1, -6] 16 = true ∧ (fourth [1, 6, -1, -6, -1, 6, 6, 6, -1, -6] 16 && fifth [1, 6, -1, -6, -1, 6, 6, 6, -1, -6] 16) = false := by decide +kernel
#print axioms tail15_0
theorem tail15_1 : third [6, 1, 6, 1, -6, 1, 1, 1, 1, -6] 10 = true ∧ (fourth [6, 1, 6, 1, -6, 1, 1, 1, 1, -6] 10 && fifth [6, 1, 6, 1, -6, 1, 1, 1, 1, -6] 10) = false := by decide +kernel
#print axioms tail15_1
theorem tail15_2 : third [1, -6, 1, 6, 1, 6, 1, 1, 1, -6] 28 = true ∧ (fourth [1, -6, 1, 6, 1, 6, 1, 1, 1, -6] 28 && fifth [1, -6, 1, 6, 1, 6, 1, 1, 1, -6] 28) = false := by decide +kernel
#print axioms tail15_2
theorem tail15_3 : third [-1, 6, 1, 1, 1, 1, -6, 1, 1, -6] 10 = true ∧ (fourth [-1, 6, 1, 1, 1, 1, -6, 1, 1, -6] 10 && fifth [-1, 6, 1, 1, 1, 1, -6, 1, 1, -6] 10) = false := by decide +kernel
#print axioms tail15_3
theorem tail15_4 : third [-1, -6, -6, -1, -1, 6, 6, 1, 1, -6] 28 = true ∧ (fourth [-1, -6, -6, -1, -1, 6, 6, 1, 1, -6] 28 && fifth [-1, -6, -6, -1, -1, 6, 6, 1, 1, -6] 28) = false := by decide +kernel
#print axioms tail15_4
end AK3.FactorLower.Shortlist
