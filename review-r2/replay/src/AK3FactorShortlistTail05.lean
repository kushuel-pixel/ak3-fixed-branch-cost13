import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail05_0 : third [-1, -6, 1, -6, -1, 6, 6, 1, -6, -1] 28 = true ∧ (fourth [-1, -6, 1, -6, -1, 6, 6, 1, -6, -1] 28 && fifth [-1, -6, 1, -6, -1, 6, 6, 1, -6, -1] 28) = false := by decide +kernel
#print axioms tail05_0
theorem tail05_1 : third [1, 6, 6, -1, 6, -1, -6, -6, -6, -1] 16 = true ∧ (fourth [1, 6, 6, -1, 6, -1, -6, -6, -6, -1] 16 && fifth [1, 6, 6, -1, 6, -1, -6, -6, -6, -1] 16) = false := by decide +kernel
#print axioms tail05_1
theorem tail05_2 : third [1, 6, 6, -1, 6, -1, -6, -6, -6, -1] 22 = true ∧ (fourth [1, 6, 6, -1, 6, -1, -6, -6, -6, -1] 22 && fifth [1, 6, 6, -1, 6, -1, -6, -6, -6, -1] 22) = false := by decide +kernel
#print axioms tail05_2
theorem tail05_3 : third [1, -6, 1, 6, 1, 1, -6, -6, -6, -1] 22 = true ∧ (fourth [1, -6, 1, 6, 1, 1, -6, -6, -6, -1] 22 && fifth [1, -6, 1, 6, 1, 1, -6, -6, -6, -1] 22) = false := by decide +kernel
#print axioms tail05_3
theorem tail05_4 : third [1, 1, -6, -6, -6, 1, -6, -6, -6, -1] 28 = true ∧ (fourth [1, 1, -6, -6, -6, 1, -6, -6, -6, -1] 28 && fifth [1, 1, -6, -6, -6, 1, -6, -6, -6, -1] 28) = false := by decide +kernel
#print axioms tail05_4
end AK3.FactorLower.Shortlist
