import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail11_0 : third [1, 6, 1, -6, -6, -6, 1, 1, -6, 1] 16 = true ∧ (fourth [1, 6, 1, -6, -6, -6, 1, 1, -6, 1] 16 && fifth [1, 6, 1, -6, -6, -6, 1, 1, -6, 1] 16) = false := by decide +kernel
#print axioms tail11_0
theorem tail11_1 : third [-6, -6, 1, 6, 6, 1, -6, 1, -6, 1] 4 = true ∧ (fourth [-6, -6, 1, 6, 6, 1, -6, 1, -6, 1] 4 && fifth [-6, -6, 1, 6, 6, 1, -6, 1, -6, 1] 4) = false := by decide +kernel
#print axioms tail11_1
theorem tail11_2 : third [6, 1, 6, 6, 1, 6, 6, 1, -6, 1] 4 = true ∧ (fourth [6, 1, 6, 6, 1, 6, 6, 1, -6, 1] 4 && fifth [6, 1, 6, 6, 1, 6, 6, 1, -6, 1] 4) = false := by decide +kernel
#print axioms tail11_2
theorem tail11_3 : third [-6, -6, 1, 6, -1, -6, -6, -6, -6, 1] 4 = true ∧ (fourth [-6, -6, 1, 6, -1, -6, -6, -6, -6, 1] 4 && fifth [-6, -6, 1, 6, -1, -6, -6, -6, -6, 1] 4) = false := by decide +kernel
#print axioms tail11_3
theorem tail11_4 : third [-6, -6, -6, 1, 6, 6, -1, -1, 6, 1] 22 = true ∧ (fourth [-6, -6, -6, 1, 6, 6, -1, -1, 6, 1] 22 && fifth [-6, -6, -6, 1, 6, 6, -1, -1, 6, 1] 22) = false := by decide +kernel
#print axioms tail11_4
end AK3.FactorLower.Shortlist
