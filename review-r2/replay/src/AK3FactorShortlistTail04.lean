import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail04_0 : third [-1, -1, -6, -6, -1, -1, -6, -1, -6, -1] 22 = true ∧ (fourth [-1, -1, -6, -6, -1, -1, -6, -1, -6, -1] 22 && fifth [-1, -1, -6, -6, -1, -1, -6, -1, -6, -1] 22) = false := by decide +kernel
#print axioms tail04_0
theorem tail04_1 : third [1, -6, -1, -6, 1, 6, 6, -1, -6, -1] 28 = true ∧ (fourth [1, -6, -1, -6, 1, 6, 6, -1, -6, -1] 28 && fifth [1, -6, -1, -6, 1, 6, 6, -1, -6, -1] 28) = false := by decide +kernel
#print axioms tail04_1
theorem tail04_2 : third [-1, -6, 1, -6, -1, -6, -6, 1, -6, -1] 4 = true ∧ (fourth [-1, -6, 1, -6, -1, -6, -6, 1, -6, -1] 4 && fifth [-1, -6, 1, -6, -1, -6, -6, 1, -6, -1] 4) = false := by decide +kernel
#print axioms tail04_2
theorem tail04_3 : third [-1, -6, 1, -6, -1, -6, -6, 1, -6, -1] 28 = true ∧ (fourth [-1, -6, 1, -6, -1, -6, -6, 1, -6, -1] 28 && fifth [-1, -6, 1, -6, -1, -6, -6, 1, -6, -1] 28) = false := by decide +kernel
#print axioms tail04_3
theorem tail04_4 : third [-1, -6, 1, -6, -1, 6, 6, 1, -6, -1] 10 = true ∧ (fourth [-1, -6, 1, -6, -1, 6, 6, 1, -6, -1] 10 && fifth [-1, -6, 1, -6, -1, 6, 6, 1, -6, -1] 10) = false := by decide +kernel
#print axioms tail04_4
end AK3.FactorLower.Shortlist
