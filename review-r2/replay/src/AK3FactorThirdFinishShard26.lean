import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard26

namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape26 :
    cutBucketRemaining (fuseBucket (cand26,cutMask26,linkMask26)) = [] := by decide +kernel
theorem ends26 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand26,cutMask26,linkMask26)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape26] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz

#print axioms ends26
end AK3.FactorLower.Shortlist
