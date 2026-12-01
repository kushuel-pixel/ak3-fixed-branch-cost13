import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard03
import AK3FactorShortlistTail03
import AK3FactorShortlistTail04
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape03 :
    cutBucketRemaining (fuseBucket (cand03,cutMask03,linkMask03)) = [([-1, -1, -6, -6, -1, -1, -6, -1, -6, -1], 4), ([-1, -1, -6, -6, -1, -1, -6, -1, -6, -1], 22), ([1, -6, -1, -6, 1, 6, 6, -1, -6, -1], 28)] := by decide +kernel
theorem ends03 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand03,cutMask03,linkMask03)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape03] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz
  · subst z
    change (fourth [-1, -1, -6, -6, -1, -1, -6, -1, -6, -1] 4 && fifth [-1, -1, -6, -6, -1, -1, -6, -1, -6, -1] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail03_4.2.symm.trans ht))
  · subst z
    change (fourth [-1, -1, -6, -6, -1, -1, -6, -1, -6, -1] 22 && fifth [-1, -1, -6, -6, -1, -1, -6, -1, -6, -1] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail04_0.2.symm.trans ht))
  · subst z
    change (fourth [1, -6, -1, -6, 1, 6, 6, -1, -6, -1] 28 && fifth [1, -6, -1, -6, 1, 6, 6, -1, -6, -1] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail04_1.2.symm.trans ht))

#print axioms ends03
end AK3.FactorLower.Shortlist
