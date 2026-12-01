import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard29
import AK3FactorShortlistTail19
import AK3FactorShortlistTail20
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape29 :
    cutBucketRemaining (fuseBucket (cand29,cutMask29,linkMask29)) = [([-6, -6, 1, 1, 6, -1, -1, 6, -1, 6], 16), ([6, -1, 6, 6, 6, 6, 1, 6, -1, 6], 28), ([-1, -1, -1, -1, -1, -1, 6, 6, -1, 6], 4), ([1, -6, -1, -1, 6, -1, 6, 6, -1, 6], 4), ([6, 6, -1, -6, -6, 1, 6, 6, -1, 6], 28), ([1, 1, -6, -1, -1, 6, 6, 6, -1, 6], 16)] := by decide +kernel
theorem ends29 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand29,cutMask29,linkMask29)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape29] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz|hz|hz
  · subst z
    change (fourth [-6, -6, 1, 1, 6, -1, -1, 6, -1, 6] 16 && fifth [-6, -6, 1, 1, 6, -1, -1, 6, -1, 6] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail19_2.2.symm.trans ht))
  · subst z
    change (fourth [6, -1, 6, 6, 6, 6, 1, 6, -1, 6] 28 && fifth [6, -1, 6, 6, 6, 6, 1, 6, -1, 6] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail19_3.2.symm.trans ht))
  · subst z
    change (fourth [-1, -1, -1, -1, -1, -1, 6, 6, -1, 6] 4 && fifth [-1, -1, -1, -1, -1, -1, 6, 6, -1, 6] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail19_4.2.symm.trans ht))
  · subst z
    change (fourth [1, -6, -1, -1, 6, -1, 6, 6, -1, 6] 4 && fifth [1, -6, -1, -1, 6, -1, 6, 6, -1, 6] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail20_0.2.symm.trans ht))
  · subst z
    change (fourth [6, 6, -1, -6, -6, 1, 6, 6, -1, 6] 28 && fifth [6, 6, -1, -6, -6, 1, 6, 6, -1, 6] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail20_1.2.symm.trans ht))
  · subst z
    change (fourth [1, 1, -6, -1, -1, 6, 6, 6, -1, 6] 16 && fifth [1, 1, -6, -1, -1, 6, 6, 6, -1, 6] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail20_2.2.symm.trans ht))

#print axioms ends29
end AK3.FactorLower.Shortlist
