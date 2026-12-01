import AK3FactorShortlistCheck
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem tail00_0 : third [6, 1, 6, -1, 6, 6, -1, -1] 28 = true ∧ (fourth [6, 1, 6, -1, 6, 6, -1, -1] 28 && fifth [6, 1, 6, -1, 6, 6, -1, -1] 28) = false := by decide +kernel
#print axioms tail00_0
theorem tail00_1 : third [-1, -1, -1, -1, -6, 1, 6, -1] 4 = true ∧ (fourth [-1, -1, -1, -1, -6, 1, 6, -1] 4 && fifth [-1, -1, -1, -1, -6, 1, 6, -1] 4) = false := by decide +kernel
#print axioms tail00_1
theorem tail00_2 : third [-1, -6, -1, -1, -6, -6, 1, 1] 28 = true ∧ (fourth [-1, -6, -1, -1, -6, -6, 1, 1] 28 && fifth [-1, -6, -1, -1, -6, -6, 1, 1] 28) = false := by decide +kernel
#print axioms tail00_2
theorem tail00_3 : third [-1, 6, -1, 6, -1, -1, -6, 1] 10 = true ∧ (fourth [-1, 6, -1, 6, -1, -1, -6, 1] 10 && fifth [-1, 6, -1, 6, -1, -1, -6, 1] 10) = false := by decide +kernel
#print axioms tail00_3
theorem tail00_4 : third [1, 1, 6, -1, -1, -6, -1, -6] 16 = true ∧ (fourth [1, 1, 6, -1, -1, -6, -1, -6] 16 && fifth [1, 1, 6, -1, -1, -6, -1, -6] 16) = false := by decide +kernel
#print axioms tail00_4
end AK3.FactorLower.Shortlist
