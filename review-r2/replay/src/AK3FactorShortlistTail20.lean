import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail20_0 : third [1, -6, -1, -1, 6, -1, 6, 6, -1, 6] 4 = true ∧ (fourth [1, -6, -1, -1, 6, -1, 6, 6, -1, 6] 4 && fifth [1, -6, -1, -1, 6, -1, 6, 6, -1, 6] 4) = false := by decide +kernel
#print axioms tail20_0
theorem tail20_1 : third [6, 6, -1, -6, -6, 1, 6, 6, -1, 6] 28 = true ∧ (fourth [6, 6, -1, -6, -6, 1, 6, 6, -1, 6] 28 && fifth [6, 6, -1, -6, -6, 1, 6, 6, -1, 6] 28) = false := by decide +kernel
#print axioms tail20_1
theorem tail20_2 : third [1, 1, -6, -1, -1, 6, 6, 6, -1, 6] 16 = true ∧ (fourth [1, 1, -6, -1, -1, 6, 6, 6, -1, 6] 16 && fifth [1, 1, -6, -1, -1, 6, 6, 6, -1, 6] 16) = false := by decide +kernel
#print axioms tail20_2
theorem tail20_3 : third [1, 1, -6, -6, -6, -6, 1, 1, 1, 6] 22 = true ∧ (fourth [1, 1, -6, -6, -6, -6, 1, 1, 1, 6] 22 && fifth [1, 1, -6, -6, -6, -6, 1, 1, 1, 6] 22) = false := by decide +kernel
#print axioms tail20_3
theorem tail20_4 : third [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 4 = true ∧ (fourth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 4 && fifth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 4) = false := by decide +kernel
#print axioms tail20_4
end AK3.FactorLower.Shortlist
