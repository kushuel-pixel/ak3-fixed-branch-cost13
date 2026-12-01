import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail22_0 : third [1, 6, 6, 6, 1, 1, -6, 1, 1, 6] 22 = true ∧ (fourth [1, 6, 6, 6, 1, 1, -6, 1, 1, 6] 22 && fifth [1, 6, 6, 6, 1, 1, -6, 1, 1, 6] 22) = false := by decide +kernel
#print axioms tail22_0
theorem tail22_1 : third [1, 6, 6, 6, 1, 1, -6, 1, 1, 6] 28 = true ∧ (fourth [1, 6, 6, 6, 1, 1, -6, 1, 1, 6] 28 && fifth [1, 6, 6, 6, 1, 1, -6, 1, 1, 6] 28) = false := by decide +kernel
#print axioms tail22_1
theorem tail22_2 : third [-1, -6, -1, -1, -6, -6, -6, 1, 1, 6] 4 = true ∧ (fourth [-1, -6, -1, -1, -6, -6, -6, 1, 1, 6] 4 && fifth [-1, -6, -1, -1, -6, -6, -6, 1, 1, 6] 4) = false := by decide +kernel
#print axioms tail22_2
theorem tail22_3 : third [-1, -6, -1, -1, -6, -6, -6, 1, 1, 6] 16 = true ∧ (fourth [-1, -6, -1, -1, -6, -6, -6, 1, 1, 6] 16 && fifth [-1, -6, -1, -1, -6, -6, -6, 1, 1, 6] 16) = false := by decide +kernel
#print axioms tail22_3
theorem tail22_4 : third [6, -1, -6, -6, -6, 1, 6, 1, 1, 6] 22 = true ∧ (fourth [6, -1, -6, -6, -6, 1, 6, 1, 1, 6] 22 && fifth [6, -1, -6, -6, -6, 1, 6, 1, 1, 6] 22) = false := by decide +kernel
#print axioms tail22_4
end AK3.FactorLower.Shortlist
