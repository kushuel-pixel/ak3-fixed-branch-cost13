import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail18_0 : third [1, 1, 1, 6, 6, -1, -1, -1, -1, 6] 10 = true ∧ (fourth [1, 1, 1, 6, 6, -1, -1, -1, -1, 6] 10 && fifth [1, 1, 1, 6, 6, -1, -1, -1, -1, 6] 10) = false := by decide +kernel
#print axioms tail18_0
theorem tail18_1 : third [6, 6, 6, 1, 1, -6, -1, -1, -1, 6] 16 = true ∧ (fourth [6, 6, 6, 1, 1, -6, -1, -1, -1, 6] 16 && fifth [6, 6, 6, 1, 1, -6, -1, -1, -1, 6] 16) = false := by decide +kernel
#print axioms tail18_1
theorem tail18_2 : third [6, -1, -1, -6, -1, -6, -6, -1, -1, 6] 28 = true ∧ (fourth [6, -1, -1, -6, -1, -6, -6, -1, -1, 6] 28 && fifth [6, -1, -1, -6, -1, -6, -6, -1, -1, 6] 28) = false := by decide +kernel
#print axioms tail18_2
theorem tail18_3 : third [-1, -1, -6, -1, -6, -6, -1, -6, -1, 6] 4 = true ∧ (fourth [-1, -1, -6, -1, -6, -6, -1, -6, -1, 6] 4 && fifth [-1, -1, -6, -1, -6, -6, -1, -6, -1, 6] 4) = false := by decide +kernel
#print axioms tail18_3
theorem tail18_4 : third [-1, -1, -6, -6, -6, 1, 1, -6, -1, 6] 22 = true ∧ (fourth [-1, -1, -6, -6, -6, 1, 1, -6, -1, 6] 22 && fifth [-1, -1, -6, -6, -6, 1, 1, -6, -1, 6] 22) = false := by decide +kernel
#print axioms tail18_4
end AK3.FactorLower.Shortlist
