import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail10_0 : third [6, 1, 6, 6, 6, -1, 6, 6, 1, 1] 28 = true ∧ (fourth [6, 1, 6, 6, 6, -1, 6, 6, 1, 1] 28 && fifth [6, 1, 6, 6, 6, -1, 6, 6, 1, 1] 28) = false := by decide +kernel
#print axioms tail10_0
theorem tail10_1 : third [6, 1, -6, -6, -1, -1, -1, -1, -6, 1] 22 = true ∧ (fourth [6, 1, -6, -6, -1, -1, -1, -1, -6, 1] 22 && fifth [6, 1, -6, -6, -1, -1, -1, -1, -6, 1] 22) = false := by decide +kernel
#print axioms tail10_1
theorem tail10_2 : third [1, 1, 1, 1, 6, -1, -1, -1, -6, 1] 16 = true ∧ (fourth [1, 1, 1, 1, 6, -1, -1, -1, -6, 1] 16 && fifth [1, 1, 1, 1, 6, -1, -1, -1, -6, 1] 16) = false := by decide +kernel
#print axioms tail10_2
theorem tail10_3 : third [-6, -1, -6, -1, -6, -1, -6, -1, -6, 1] 22 = true ∧ (fourth [-6, -1, -6, -1, -6, -1, -6, -1, -6, 1] 22 && fifth [-6, -1, -6, -1, -6, -1, -6, -1, -6, 1] 22) = false := by decide +kernel
#print axioms tail10_3
theorem tail10_4 : third [1, 6, 1, 1, 6, -1, -6, -1, -6, 1] 4 = true ∧ (fourth [1, 6, 1, 1, 6, -1, -6, -1, -6, 1] 4 && fifth [1, 6, 1, 1, 6, -1, -6, -1, -6, 1] 4) = false := by decide +kernel
#print axioms tail10_4
end AK3.FactorLower.Shortlist
