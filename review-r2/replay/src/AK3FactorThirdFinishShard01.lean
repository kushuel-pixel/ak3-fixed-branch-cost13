import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard01
import AK3FactorShortlistTail02
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape01 :
    cutBucketRemaining (fuseBucket (cand01,cutMask01,linkMask01)) = [([1, -6, 1, 1, 1, 1, -6, -6, -1, -1], 22)] := by decide +kernel
theorem ends01 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand01,cutMask01,linkMask01)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape01] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  change (fourth [1, -6, 1, 1, 1, 1, -6, -6, -1, -1] 22 && fifth [1, -6, 1, 1, 1, 1, -6, -6, -1, -1] 22) = true at ht
  exact False.elim (Bool.false_ne_true (tail02_4.2.symm.trans ht))

#print axioms ends01
end AK3.FactorLower.Shortlist
