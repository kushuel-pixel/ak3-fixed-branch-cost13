import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail09_0 : third [-6, -6, 1, 1, 6, 6, 1, -6, 1, 1] 22 = true ∧ (fourth [-6, -6, 1, 1, 6, 6, 1, -6, 1, 1] 22 && fifth [-6, -6, 1, 1, 6, 6, 1, -6, 1, 1] 22) = false := by decide +kernel
#print axioms tail09_0
theorem tail09_1 : third [-1, -6, -1, 6, 1, -6, -1, 6, 1, 1] 28 = true ∧ (fourth [-1, -6, -1, 6, 1, -6, -1, 6, 1, 1] 28 && fifth [-1, -6, -1, 6, 1, -6, -1, 6, 1, 1] 28) = false := by decide +kernel
#print axioms tail09_1
theorem tail09_2 : third [-6, -6, -6, 1, 1, -6, 1, 6, 1, 1] 28 = true ∧ (fourth [-6, -6, -6, 1, 1, -6, 1, 6, 1, 1] 28 && fifth [-6, -6, -6, 1, 1, -6, 1, 6, 1, 1] 28) = false := by decide +kernel
#print axioms tail09_2
theorem tail09_3 : third [1, 1, -6, -6, -6, -6, 1, 6, 1, 1] 22 = true ∧ (fourth [1, 1, -6, -6, -6, -6, 1, 6, 1, 1] 22 && fifth [1, 1, -6, -6, -6, -6, 1, 6, 1, 1] 22) = false := by decide +kernel
#print axioms tail09_3
theorem tail09_4 : third [6, 1, -6, -6, -6, -1, 6, 6, 1, 1] 4 = true ∧ (fourth [6, 1, -6, -6, -6, -1, 6, 6, 1, 1] 4 && fifth [6, 1, -6, -6, -6, -1, 6, 6, 1, 1] 4) = false := by decide +kernel
#print axioms tail09_4
end AK3.FactorLower.Shortlist
