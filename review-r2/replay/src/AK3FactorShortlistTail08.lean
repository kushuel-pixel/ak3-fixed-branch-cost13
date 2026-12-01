import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail08_0 : third [-1, -1, -1, -6, -1, -6, -6, 1, 1, 1] 10 = true ∧ (fourth [-1, -1, -1, -6, -1, -6, -6, 1, 1, 1] 10 && fifth [-1, -1, -1, -6, -1, -6, -6, 1, 1, 1] 10) = false := by decide +kernel
#print axioms tail08_0
theorem tail08_1 : third [-1, -1, -1, -6, -1, -6, -6, 1, 1, 1] 22 = true ∧ (fourth [-1, -1, -1, -6, -1, -6, -6, 1, 1, 1] 22 && fifth [-1, -1, -1, -6, -1, -6, -6, 1, 1, 1] 22) = false := by decide +kernel
#print axioms tail08_1
theorem tail08_2 : third [1, 1, 1, -6, -1, -6, -6, 1, 1, 1] 16 = true ∧ (fourth [1, 1, 1, -6, -1, -6, -6, 1, 1, 1] 16 && fifth [1, 1, 1, -6, -1, -6, -6, 1, 1, 1] 16) = false := by decide +kernel
#print axioms tail08_2
theorem tail08_3 : third [1, 1, 1, -6, -1, -6, -6, 1, 1, 1] 22 = true ∧ (fourth [1, 1, 1, -6, -1, -6, -6, 1, 1, 1] 22 && fifth [1, 1, 1, -6, -1, -6, -6, 1, 1, 1] 22) = false := by decide +kernel
#print axioms tail08_3
theorem tail08_4 : third [-1, -1, 6, -1, -1, -6, -1, -6, 1, 1] 28 = true ∧ (fourth [-1, -1, 6, -1, -1, -6, -1, -6, 1, 1] 28 && fifth [-1, -1, 6, -1, -1, -6, -1, -6, 1, 1] 28) = false := by decide +kernel
#print axioms tail08_4
end AK3.FactorLower.Shortlist
