import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail25_0 : third [6, 6, -1, -6, 1, -6, -6, -1, 6, 6] 16 = true ∧ (fourth [6, 6, -1, -6, 1, -6, -6, -1, 6, 6] 16 && fifth [6, 6, -1, -6, 1, -6, -6, -1, 6, 6] 16) = false := by decide +kernel
#print axioms tail25_0
theorem tail25_1 : third [6, 6, -1, -6, 1, -6, -6, -1, 6, 6] 22 = true ∧ (fourth [6, 6, -1, -6, 1, -6, -6, -1, 6, 6] 22 && fifth [6, 6, -1, -6, 1, -6, -6, -1, 6, 6] 22) = false := by decide +kernel
#print axioms tail25_1
theorem tail25_2 : third [1, 1, 6, 1, -6, -6, -6, -1, 6, 6] 16 = true ∧ (fourth [1, 1, 6, 1, -6, -6, -6, -1, 6, 6] 16 && fifth [1, 1, 6, 1, -6, -6, -6, -1, 6, 6] 16) = false := by decide +kernel
#print axioms tail25_2
theorem tail25_3 : third [1, 1, -6, -6, 1, -6, 1, 1, 6, 6] 4 = true ∧ (fourth [1, 1, -6, -6, 1, -6, 1, 1, 6, 6] 4 && fifth [1, 1, -6, -6, 1, -6, 1, 1, 6, 6] 4) = false := by decide +kernel
#print axioms tail25_3
theorem tail25_4 : third [-6, -1, -6, 1, -6, -6, 1, 1, 6, 6] 22 = true ∧ (fourth [-6, -1, -6, 1, -6, -6, 1, 1, 6, 6] 22 && fifth [-6, -1, -6, 1, -6, -6, 1, 1, 6, 6] 22) = false := by decide +kernel
#print axioms tail25_4
end AK3.FactorLower.Shortlist
