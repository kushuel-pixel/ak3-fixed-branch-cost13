import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard14
import AK3FactorShortlistTail11
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape14 :
    cutBucketRemaining (fuseBucket (cand14,cutMask14,linkMask14)) = [([-6, -6, 1, 6, -1, -6, -6, -6, -6, 1], 4)] := by decide +kernel
theorem ends14 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand14,cutMask14,linkMask14)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape14] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  change (fourth [-6, -6, 1, 6, -1, -6, -6, -6, -6, 1] 4 && fifth [-6, -6, 1, 6, -1, -6, -6, -6, -6, 1] 4) = true at ht
  exact False.elim (Bool.false_ne_true (tail11_3.2.symm.trans ht))

#print axioms ends14
end AK3.FactorLower.Shortlist
