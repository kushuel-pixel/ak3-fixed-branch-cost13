import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard21
import AK3FactorShortlistTail15
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape21 :
    cutBucketRemaining (fuseBucket (cand21,cutMask21,linkMask21)) = [([6, 1, 6, 1, -6, 1, 1, 1, 1, -6], 10), ([1, -6, 1, 6, 1, 6, 1, 1, 1, -6], 28), ([-1, 6, 1, 1, 1, 1, -6, 1, 1, -6], 10), ([-1, -6, -6, -1, -1, 6, 6, 1, 1, -6], 28)] := by decide +kernel
theorem ends21 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand21,cutMask21,linkMask21)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape21] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz
  · subst z
    change (fourth [6, 1, 6, 1, -6, 1, 1, 1, 1, -6] 10 && fifth [6, 1, 6, 1, -6, 1, 1, 1, 1, -6] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail15_1.2.symm.trans ht))
  · subst z
    change (fourth [1, -6, 1, 6, 1, 6, 1, 1, 1, -6] 28 && fifth [1, -6, 1, 6, 1, 6, 1, 1, 1, -6] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail15_2.2.symm.trans ht))
  · subst z
    change (fourth [-1, 6, 1, 1, 1, 1, -6, 1, 1, -6] 10 && fifth [-1, 6, 1, 1, 1, 1, -6, 1, 1, -6] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail15_3.2.symm.trans ht))
  · subst z
    change (fourth [-1, -6, -6, -1, -1, 6, 6, 1, 1, -6] 28 && fifth [-1, -6, -6, -1, -1, 6, 6, 1, 1, -6] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail15_4.2.symm.trans ht))

#print axioms ends21
end AK3.FactorLower.Shortlist
