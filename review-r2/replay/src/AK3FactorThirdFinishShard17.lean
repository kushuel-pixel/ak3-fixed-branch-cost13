import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard17
import AK3FactorShortlistTail13
import AK3FactorShortlistTail14
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape17 :
    cutBucketRemaining (fuseBucket (cand17,cutMask17,linkMask17)) = [([-6, -1, -1, -6, -1, -6, 1, 6, 6, 1], 4), ([6, 1, -6, 1, 6, 6, 1, 6, 6, 1], 10), ([1, 1, -6, -6, -6, -1, 6, 6, 6, 1], 16)] := by decide +kernel
theorem ends17 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand17,cutMask17,linkMask17)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape17] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz
  · subst z
    change (fourth [-6, -1, -1, -6, -1, -6, 1, 6, 6, 1] 4 && fifth [-6, -1, -1, -6, -1, -6, 1, 6, 6, 1] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail13_3.2.symm.trans ht))
  · subst z
    change (fourth [6, 1, -6, 1, 6, 6, 1, 6, 6, 1] 10 && fifth [6, 1, -6, 1, 6, 6, 1, 6, 6, 1] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail13_4.2.symm.trans ht))
  · subst z
    change (fourth [1, 1, -6, -6, -6, -1, 6, 6, 6, 1] 16 && fifth [1, 1, -6, -6, -6, -1, 6, 6, 6, 1] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail14_0.2.symm.trans ht))

#print axioms ends17
end AK3.FactorLower.Shortlist
