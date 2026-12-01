import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail24_0 : third [-1, -6, 1, 1, 6, -1, 6, 6, 1, 6] 4 = true ∧ (fourth [-1, -6, 1, 1, 6, -1, 6, 6, 1, 6] 4 && fifth [-1, -6, 1, 1, 6, -1, 6, 6, 1, 6] 4) = false := by decide +kernel
#print axioms tail24_0
theorem tail24_1 : third [-1, -6, 1, 1, 6, -1, 6, 6, 1, 6] 28 = true ∧ (fourth [-1, -6, 1, 1, 6, -1, 6, 6, 1, 6] 28 && fifth [-1, -6, 1, 1, 6, -1, 6, 6, 1, 6] 28) = false := by decide +kernel
#print axioms tail24_1
theorem tail24_2 : third [-6, 1, 1, 1, 1, 6, 6, 6, 1, 6] 22 = true ∧ (fourth [-6, 1, 1, 1, 1, 6, 6, 6, 1, 6] 22 && fifth [-6, 1, 1, 1, 1, 6, 6, 6, 1, 6] 22) = false := by decide +kernel
#print axioms tail24_2
theorem tail24_3 : third [6, -1, -1, 6, 1, -6, -1, -1, 6, 6] 10 = true ∧ (fourth [6, -1, -1, 6, 1, -6, -1, -1, 6, 6] 10 && fifth [6, -1, -1, 6, 1, -6, -1, -1, 6, 6] 10) = false := by decide +kernel
#print axioms tail24_3
theorem tail24_4 : third [1, 6, 1, 1, 6, 6, -1, -1, 6, 6] 16 = true ∧ (fourth [1, 6, 1, 1, 6, 6, -1, -1, 6, 6] 16 && fifth [1, 6, 1, 1, 6, 6, -1, -1, 6, 6] 16) = false := by decide +kernel
#print axioms tail24_4
end AK3.FactorLower.Shortlist
