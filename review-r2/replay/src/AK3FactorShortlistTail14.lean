import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail14_0 : third [1, 1, -6, -6, -6, -1, 6, 6, 6, 1] 16 = true ∧ (fourth [1, 1, -6, -6, -6, -1, 6, 6, 6, 1] 16 && fifth [1, 1, -6, -6, -6, -1, 6, 6, 6, 1] 16) = false := by decide +kernel
#print axioms tail14_0
theorem tail14_1 : third [6, 6, 6, 1, 6, -1, -6, -1, -1, -6] 28 = true ∧ (fourth [6, 6, 6, 1, 6, -1, -6, -1, -1, -6] 28 && fifth [6, 6, 6, 1, 6, -1, -6, -1, -1, -6] 28) = false := by decide +kernel
#print axioms tail14_1
theorem tail14_2 : third [6, 6, 1, 1, -6, -1, -1, 6, -1, -6] 16 = true ∧ (fourth [6, 6, 1, 1, -6, -1, -1, 6, -1, -6] 16 && fifth [6, 6, 1, 1, -6, -1, -1, 6, -1, -6] 16) = false := by decide +kernel
#print axioms tail14_2
theorem tail14_3 : third [6, 1, -6, -1, -1, 6, -1, 6, -1, -6] 10 = true ∧ (fourth [6, 1, -6, -1, -1, 6, -1, 6, -1, -6] 10 && fifth [6, 1, -6, -1, -1, 6, -1, 6, -1, -6] 10) = false := by decide +kernel
#print axioms tail14_3
theorem tail14_4 : third [1, 6, 1, 1, -6, -1, 6, 6, -1, -6] 28 = true ∧ (fourth [1, 6, 1, 1, -6, -1, 6, 6, -1, -6] 28 && fifth [1, 6, 1, 1, -6, -1, 6, 6, -1, -6] 28) = false := by decide +kernel
#print axioms tail14_4
end AK3.FactorLower.Shortlist
