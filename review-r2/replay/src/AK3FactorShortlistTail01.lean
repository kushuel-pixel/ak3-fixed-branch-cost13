import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail01_0 : third [-6, 1, -6, -6, -6, 1, -6, -6] 10 = true ∧ (fourth [-6, 1, -6, -6, -6, 1, -6, -6] 10 && fifth [-6, 1, -6, -6, -6, 1, -6, -6] 10) = false := by decide +kernel
#print axioms tail01_0
theorem tail01_1 : third [-6, 1, 6, 1, -6, -1, -1, 6] 22 = true ∧ (fourth [-6, 1, 6, 1, -6, -1, -1, 6] 22 && fifth [-6, 1, 6, 1, -6, -1, -1, 6] 22) = false := by decide +kernel
#print axioms tail01_1
theorem tail01_2 : third [1, -6, -1, 6, -1, -6, -1, 6] 10 = true ∧ (fourth [1, -6, -1, 6, -1, -6, -1, 6] 10 && fifth [1, -6, -1, 6, -1, -6, -1, 6] 10) = false := by decide +kernel
#print axioms tail01_2
theorem tail01_3 : third [-6, -1, -1, -6, -6, -6, 1, 6] 22 = true ∧ (fourth [-6, -1, -1, -6, -6, -6, 1, 6] 22 && fifth [-6, -1, -1, -6, -6, -6, 1, 6] 22) = false := by decide +kernel
#print axioms tail01_3
theorem tail01_4 : third [-1, 6, 1, -6, -6, -1, 6, 6] 28 = true ∧ (fourth [-1, 6, 1, -6, -6, -1, 6, 6] 28 && fifth [-1, 6, 1, -6, -6, -1, 6, 6] 28) = false := by decide +kernel
#print axioms tail01_4
end AK3.FactorLower.Shortlist
