import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard19
import AK3FactorShortlistTail00
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape19 :
    cutBucketRemaining (fuseBucket (cand19,cutMask19,linkMask19)) = [([1, 1, 6, -1, -1, -6, -1, -6], 16)] := by decide +kernel
theorem ends19 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand19,cutMask19,linkMask19)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape19] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  change (fourth [1, 1, 6, -1, -1, -6, -1, -6] 16 && fifth [1, 1, 6, -1, -1, -6, -1, -6] 16) = true at ht
  exact False.elim (Bool.false_ne_true (tail00_4.2.symm.trans ht))

#print axioms ends19
end AK3.FactorLower.Shortlist
