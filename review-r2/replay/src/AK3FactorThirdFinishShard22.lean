import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard22
import AK3FactorShortlistTail16
import AK3FactorShortlistTail17
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape22 :
    cutBucketRemaining (fuseBucket (cand22,cutMask22,linkMask22)) = [([6, 6, 6, 1, -6, -6, -1, -6, 1, -6], 4), ([1, 6, 6, 1, -6, 1, 1, -6, 1, -6], 10), ([-6, -6, -1, -6, -1, 6, 1, -6, 1, -6], 16), ([-6, -6, -1, -6, -1, 6, 1, -6, 1, -6], 22), ([1, -6, -6, -1, -6, -6, -6, -6, 1, -6], 4), ([1, -6, -6, -1, -6, -6, -6, -6, 1, -6], 10)] := by decide +kernel
theorem ends22 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand22,cutMask22,linkMask22)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape22] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz|hz|hz
  · subst z
    change (fourth [6, 6, 6, 1, -6, -6, -1, -6, 1, -6] 4 && fifth [6, 6, 6, 1, -6, -6, -1, -6, 1, -6] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail16_0.2.symm.trans ht))
  · subst z
    change (fourth [1, 6, 6, 1, -6, 1, 1, -6, 1, -6] 10 && fifth [1, 6, 6, 1, -6, 1, 1, -6, 1, -6] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail16_1.2.symm.trans ht))
  · subst z
    change (fourth [-6, -6, -1, -6, -1, 6, 1, -6, 1, -6] 16 && fifth [-6, -6, -1, -6, -1, 6, 1, -6, 1, -6] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail16_2.2.symm.trans ht))
  · subst z
    change (fourth [-6, -6, -1, -6, -1, 6, 1, -6, 1, -6] 22 && fifth [-6, -6, -1, -6, -1, 6, 1, -6, 1, -6] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail16_3.2.symm.trans ht))
  · subst z
    change (fourth [1, -6, -6, -1, -6, -6, -6, -6, 1, -6] 4 && fifth [1, -6, -6, -1, -6, -6, -6, -6, 1, -6] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail16_4.2.symm.trans ht))
  · subst z
    change (fourth [1, -6, -6, -1, -6, -6, -6, -6, 1, -6] 10 && fifth [1, -6, -6, -1, -6, -6, -6, -6, 1, -6] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail17_0.2.symm.trans ht))

#print axioms ends22
end AK3.FactorLower.Shortlist
