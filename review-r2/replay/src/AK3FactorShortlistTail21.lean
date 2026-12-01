import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail21_0 : third [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 10 = true ∧ (fourth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 10 && fifth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 10) = false := by decide +kernel
#print axioms tail21_0
theorem tail21_1 : third [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 16 = true ∧ (fourth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 16 && fifth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 16) = false := by decide +kernel
#print axioms tail21_1
theorem tail21_2 : third [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 22 = true ∧ (fourth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 22 && fifth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 22) = false := by decide +kernel
#print axioms tail21_2
theorem tail21_3 : third [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 28 = true ∧ (fourth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 28 && fifth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 28) = false := by decide +kernel
#print axioms tail21_3
theorem tail21_4 : third [-1, -1, -6, -1, 6, -1, -6, 1, 1, 6] 10 = true ∧ (fourth [-1, -1, -6, -1, 6, -1, -6, 1, 1, 6] 10 && fifth [-1, -1, -6, -1, 6, -1, -6, 1, 1, 6] 10) = false := by decide +kernel
#print axioms tail21_4
end AK3.FactorLower.Shortlist
