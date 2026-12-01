import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail19_0 : third [6, 1, 1, 6, -1, -1, -6, -6, -1, 6] 16 = true ∧ (fourth [6, 1, 1, 6, -1, -1, -6, -6, -1, 6] 16 && fifth [6, 1, 1, 6, -1, -1, -6, -6, -1, 6] 16) = false := by decide +kernel
#print axioms tail19_0
theorem tail19_1 : third [1, 6, -1, -1, -6, -1, -6, -6, -1, 6] 16 = true ∧ (fourth [1, 6, -1, -1, -6, -1, -6, -6, -1, 6] 16 && fifth [1, 6, -1, -1, -6, -1, -6, -6, -1, 6] 16) = false := by decide +kernel
#print axioms tail19_1
theorem tail19_2 : third [-6, -6, 1, 1, 6, -1, -1, 6, -1, 6] 16 = true ∧ (fourth [-6, -6, 1, 1, 6, -1, -1, 6, -1, 6] 16 && fifth [-6, -6, 1, 1, 6, -1, -1, 6, -1, 6] 16) = false := by decide +kernel
#print axioms tail19_2
theorem tail19_3 : third [6, -1, 6, 6, 6, 6, 1, 6, -1, 6] 28 = true ∧ (fourth [6, -1, 6, 6, 6, 6, 1, 6, -1, 6] 28 && fifth [6, -1, 6, 6, 6, 6, 1, 6, -1, 6] 28) = false := by decide +kernel
#print axioms tail19_3
theorem tail19_4 : third [-1, -1, -1, -1, -1, -1, 6, 6, -1, 6] 4 = true ∧ (fourth [-1, -1, -1, -1, -1, -1, 6, 6, -1, 6] 4 && fifth [-1, -1, -1, -1, -1, -1, 6, 6, -1, 6] 4) = false := by decide +kernel
#print axioms tail19_4
end AK3.FactorLower.Shortlist
