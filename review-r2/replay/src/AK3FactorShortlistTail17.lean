import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail17_0 : third [1, -6, -6, -1, -6, -6, -6, -6, 1, -6] 10 = true ∧ (fourth [1, -6, -6, -1, -6, -6, -6, -6, 1, -6] 10 && fifth [1, -6, -6, -1, -6, -6, -6, -6, 1, -6] 10) = false := by decide +kernel
#print axioms tail17_0
theorem tail17_1 : third [1, -6, -1, -1, -6, -1, 6, 6, 1, -6] 4 = true ∧ (fourth [1, -6, -1, -1, -6, -1, 6, 6, 1, -6] 4 && fifth [1, -6, -1, -1, -6, -1, 6, 6, 1, -6] 4) = false := by decide +kernel
#print axioms tail17_1
theorem tail17_2 : third [-6, 1, 6, 1, 1, 6, 6, 1, -6, -6] 16 = true ∧ (fourth [-6, 1, 6, 1, 1, 6, 6, 1, -6, -6] 16 && fifth [-6, 1, 6, 1, 1, 6, 6, 1, -6, -6] 16) = false := by decide +kernel
#print axioms tail17_2
theorem tail17_3 : third [-6, -1, 6, 1, -6, -1, -1, -1, -1, 6] 4 = true ∧ (fourth [-6, -1, 6, 1, -6, -1, -1, -1, -1, 6] 4 && fifth [-6, -1, 6, 1, -6, -1, -1, -1, -1, 6] 4) = false := by decide +kernel
#print axioms tail17_3
theorem tail17_4 : third [6, -1, 6, 1, 6, -1, -1, -1, -1, 6] 4 = true ∧ (fourth [6, -1, 6, 1, 6, -1, -1, -1, -1, 6] 4 && fifth [6, -1, 6, 1, 6, -1, -1, -1, -1, 6] 4) = false := by decide +kernel
#print axioms tail17_4
end AK3.FactorLower.Shortlist
