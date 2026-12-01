import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard09
import AK3FactorShortlistTail08
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape09 :
    cutBucketRemaining (fuseBucket (cand09,cutMask09,linkMask09)) = [([-1, -1, -1, -6, -1, -6, -6, 1, 1, 1], 10), ([-1, -1, -1, -6, -1, -6, -6, 1, 1, 1], 22), ([1, 1, 1, -6, -1, -6, -6, 1, 1, 1], 16), ([1, 1, 1, -6, -1, -6, -6, 1, 1, 1], 22)] := by decide +kernel
theorem ends09 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand09,cutMask09,linkMask09)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape09] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz
  · subst z
    change (fourth [-1, -1, -1, -6, -1, -6, -6, 1, 1, 1] 10 && fifth [-1, -1, -1, -6, -1, -6, -6, 1, 1, 1] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail08_0.2.symm.trans ht))
  · subst z
    change (fourth [-1, -1, -1, -6, -1, -6, -6, 1, 1, 1] 22 && fifth [-1, -1, -1, -6, -1, -6, -6, 1, 1, 1] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail08_1.2.symm.trans ht))
  · subst z
    change (fourth [1, 1, 1, -6, -1, -6, -6, 1, 1, 1] 16 && fifth [1, 1, 1, -6, -1, -6, -6, 1, 1, 1] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail08_2.2.symm.trans ht))
  · subst z
    change (fourth [1, 1, 1, -6, -1, -6, -6, 1, 1, 1] 22 && fifth [1, 1, 1, -6, -1, -6, -6, 1, 1, 1] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail08_3.2.symm.trans ht))

#print axioms ends09
end AK3.FactorLower.Shortlist
