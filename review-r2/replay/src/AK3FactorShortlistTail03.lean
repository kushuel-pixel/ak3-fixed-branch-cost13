import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail03_0 : third [6, 6, 6, -1, -1, -6, 1, 6, -1, -1] 22 = true ∧ (fourth [6, 6, 6, -1, -1, -6, 1, 6, -1, -1] 22 && fifth [6, 6, 6, -1, -1, -6, 1, 6, -1, -1] 22) = false := by decide +kernel
#print axioms tail03_0
theorem tail03_1 : third [-1, -6, 1, 6, 1, -6, 1, 6, -1, -1] 4 = true ∧ (fourth [-1, -6, 1, 6, 1, -6, 1, 6, -1, -1] 4 && fifth [-1, -6, 1, 6, 1, -6, 1, 6, -1, -1] 4) = false := by decide +kernel
#print axioms tail03_1
theorem tail03_2 : third [-1, -6, 1, 6, 1, -6, 1, 6, -1, -1] 10 = true ∧ (fourth [-1, -6, 1, 6, 1, -6, 1, 6, -1, -1] 10 && fifth [-1, -6, 1, 6, 1, -6, 1, 6, -1, -1] 10) = false := by decide +kernel
#print axioms tail03_2
theorem tail03_3 : third [-6, 1, 1, 6, -1, 6, 6, 6, -1, -1] 4 = true ∧ (fourth [-6, 1, 1, 6, -1, 6, 6, 6, -1, -1] 4 && fifth [-6, 1, 1, 6, -1, 6, 6, 6, -1, -1] 4) = false := by decide +kernel
#print axioms tail03_3
theorem tail03_4 : third [-1, -1, -6, -6, -1, -1, -6, -1, -6, -1] 4 = true ∧ (fourth [-1, -1, -6, -6, -1, -1, -6, -1, -6, -1] 4 && fifth [-1, -1, -6, -6, -1, -1, -6, -1, -6, -1] 4) = false := by decide +kernel
#print axioms tail03_4
end AK3.FactorLower.Shortlist
