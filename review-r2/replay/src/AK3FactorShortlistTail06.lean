import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail06_0 : third [6, 6, 1, 1, 6, 1, -6, -6, -6, -1] 10 = true ∧ (fourth [6, 6, 1, 1, 6, 1, -6, -6, -6, -1] 10 && fifth [6, 6, 1, 1, 6, 1, -6, -6, -6, -1] 10) = false := by decide +kernel
#print axioms tail06_0
theorem tail06_1 : third [-1, 6, -1, -1, -1, 6, -1, -1, 6, -1] 16 = true ∧ (fourth [-1, 6, -1, -1, -1, 6, -1, -1, 6, -1] 16 && fifth [-1, 6, -1, -1, -1, 6, -1, -1, 6, -1] 16) = false := by decide +kernel
#print axioms tail06_1
theorem tail06_2 : third [6, 6, 1, -6, -6, 1, -6, -1, 6, -1] 28 = true ∧ (fourth [6, 6, 1, -6, -6, 1, -6, -1, 6, -1] 28 && fifth [6, 6, 1, -6, -6, 1, -6, -1, 6, -1] 28) = false := by decide +kernel
#print axioms tail06_2
theorem tail06_3 : third [1, 6, -1, -1, 6, -1, 6, -1, 6, -1] 10 = true ∧ (fourth [1, 6, -1, -1, 6, -1, 6, -1, 6, -1] 10 && fifth [1, 6, -1, -1, 6, -1, 6, -1, 6, -1] 10) = false := by decide +kernel
#print axioms tail06_3
theorem tail06_4 : third [-1, 6, 1, 6, -1, -6, -6, 1, 6, -1] 4 = true ∧ (fourth [-1, 6, 1, 6, -1, -6, -6, 1, 6, -1] 4 && fifth [-1, 6, 1, 6, -1, -6, -6, 1, 6, -1] 4) = false := by decide +kernel
#print axioms tail06_4
end AK3.FactorLower.Shortlist
