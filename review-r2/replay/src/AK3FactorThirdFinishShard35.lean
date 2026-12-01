import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard35
import AK3FactorShortlistTail26
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape35 :
    cutBucketRemaining (fuseBucket (cand35,cutMask35,linkMask35)) = [([-1, -1, -6, 1, 1, 6, 1, 6, 6, 6], 10), ([-6, 1, 6, 6, 6, 1, 6, 6, 6, 6], 10)] := by decide +kernel
theorem ends35 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand35,cutMask35,linkMask35)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape35] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz
  · subst z
    change (fourth [-1, -1, -6, 1, 1, 6, 1, 6, 6, 6] 10 && fifth [-1, -1, -6, 1, 1, 6, 1, 6, 6, 6] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail26_2.2.symm.trans ht))
  · subst z
    change (fourth [-6, 1, 6, 6, 6, 1, 6, 6, 6, 6] 10 && fifth [-6, 1, 6, 6, 6, 1, 6, 6, 6, 6] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail26_3.2.symm.trans ht))


#print axioms ends35
end AK3.FactorLower.Shortlist
