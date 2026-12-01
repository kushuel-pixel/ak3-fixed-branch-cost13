import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard04
import AK3FactorShortlistTail04
import AK3FactorShortlistTail05
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape04 :
    cutBucketRemaining (fuseBucket (cand04,cutMask04,linkMask04)) = [([-1, -6, 1, -6, -1, -6, -6, 1, -6, -1], 4), ([-1, -6, 1, -6, -1, -6, -6, 1, -6, -1], 28), ([-1, -6, 1, -6, -1, 6, 6, 1, -6, -1], 10), ([-1, -6, 1, -6, -1, 6, 6, 1, -6, -1], 28)] := by decide +kernel
theorem ends04 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand04,cutMask04,linkMask04)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape04] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz
  · subst z
    change (fourth [-1, -6, 1, -6, -1, -6, -6, 1, -6, -1] 4 && fifth [-1, -6, 1, -6, -1, -6, -6, 1, -6, -1] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail04_2.2.symm.trans ht))
  · subst z
    change (fourth [-1, -6, 1, -6, -1, -6, -6, 1, -6, -1] 28 && fifth [-1, -6, 1, -6, -1, -6, -6, 1, -6, -1] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail04_3.2.symm.trans ht))
  · subst z
    change (fourth [-1, -6, 1, -6, -1, 6, 6, 1, -6, -1] 10 && fifth [-1, -6, 1, -6, -1, 6, 6, 1, -6, -1] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail04_4.2.symm.trans ht))
  · subst z
    change (fourth [-1, -6, 1, -6, -1, 6, 6, 1, -6, -1] 28 && fifth [-1, -6, 1, -6, -1, 6, 6, 1, -6, -1] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail05_0.2.symm.trans ht))

#print axioms ends04
end AK3.FactorLower.Shortlist
