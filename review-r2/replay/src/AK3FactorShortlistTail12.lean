import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail12_0 : third [-6, 1, 1, 6, 1, 1, -6, -1, 6, 1] 16 = true ∧ (fourth [-6, 1, 1, 6, 1, 1, -6, -1, 6, 1] 16 && fifth [-6, 1, 1, 6, 1, 1, -6, -1, 6, 1] 16) = false := by decide +kernel
#print axioms tail12_0
theorem tail12_1 : third [-1, 6, -1, 6, 1, -6, -6, -1, 6, 1] 10 = true ∧ (fourth [-1, 6, -1, 6, 1, -6, -6, -1, 6, 1] 10 && fifth [-1, 6, -1, 6, 1, -6, -6, -1, 6, 1] 10) = false := by decide +kernel
#print axioms tail12_1
theorem tail12_2 : third [6, -1, 6, 1, -6, 1, -6, 1, 6, 1] 4 = true ∧ (fourth [6, -1, 6, 1, -6, 1, -6, 1, 6, 1] 4 && fifth [6, -1, 6, 1, -6, 1, -6, 1, 6, 1] 4) = false := by decide +kernel
#print axioms tail12_2
theorem tail12_3 : third [-1, -6, -1, -1, 6, 1, -6, 1, 6, 1] 4 = true ∧ (fourth [-1, -6, -1, -1, 6, 1, -6, 1, 6, 1] 4 && fifth [-1, -6, -1, -1, 6, 1, -6, 1, 6, 1] 4) = false := by decide +kernel
#print axioms tail12_3
theorem tail12_4 : third [-1, -6, -1, -1, 6, 1, -6, 1, 6, 1] 10 = true ∧ (fourth [-1, -6, -1, -1, 6, 1, -6, 1, 6, 1] 10 && fifth [-1, -6, -1, -1, 6, 1, -6, 1, 6, 1] 10) = false := by decide +kernel
#print axioms tail12_4
end AK3.FactorLower.Shortlist
