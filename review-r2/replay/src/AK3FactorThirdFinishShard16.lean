import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard16
import AK3FactorShortlistTail12
import AK3FactorShortlistTail13
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape16 :
    cutBucketRemaining (fuseBucket (cand16,cutMask16,linkMask16)) = [([6, -1, 6, 1, -6, 1, -6, 1, 6, 1], 4), ([-1, -6, -1, -1, 6, 1, -6, 1, 6, 1], 4), ([-1, -6, -1, -1, 6, 1, -6, 1, 6, 1], 10), ([1, 6, 6, 1, -6, -6, -6, 1, 6, 1], 16), ([1, -6, -6, -1, -1, -1, 6, 1, 6, 1], 28), ([-6, -6, 1, -6, -6, -1, 6, 1, 6, 1], 16)] := by decide +kernel
theorem ends16 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand16,cutMask16,linkMask16)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape16] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz|hz|hz
  · subst z
    change (fourth [6, -1, 6, 1, -6, 1, -6, 1, 6, 1] 4 && fifth [6, -1, 6, 1, -6, 1, -6, 1, 6, 1] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail12_2.2.symm.trans ht))
  · subst z
    change (fourth [-1, -6, -1, -1, 6, 1, -6, 1, 6, 1] 4 && fifth [-1, -6, -1, -1, 6, 1, -6, 1, 6, 1] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail12_3.2.symm.trans ht))
  · subst z
    change (fourth [-1, -6, -1, -1, 6, 1, -6, 1, 6, 1] 10 && fifth [-1, -6, -1, -1, 6, 1, -6, 1, 6, 1] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail12_4.2.symm.trans ht))
  · subst z
    change (fourth [1, 6, 6, 1, -6, -6, -6, 1, 6, 1] 16 && fifth [1, 6, 6, 1, -6, -6, -6, 1, 6, 1] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail13_0.2.symm.trans ht))
  · subst z
    change (fourth [1, -6, -6, -1, -1, -1, 6, 1, 6, 1] 28 && fifth [1, -6, -6, -1, -1, -1, 6, 1, 6, 1] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail13_1.2.symm.trans ht))
  · subst z
    change (fourth [-6, -6, 1, -6, -6, -1, 6, 1, 6, 1] 16 && fifth [-6, -6, 1, -6, -6, -1, 6, 1, 6, 1] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail13_2.2.symm.trans ht))

#print axioms ends16
end AK3.FactorLower.Shortlist
