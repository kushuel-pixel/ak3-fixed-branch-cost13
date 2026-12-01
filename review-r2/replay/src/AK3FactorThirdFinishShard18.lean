import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard18
import AK3FactorShortlistTail14
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape18 :
    cutBucketRemaining (fuseBucket (cand18,cutMask18,linkMask18)) = [([6, 6, 6, 1, 6, -1, -6, -1, -1, -6], 28)] := by decide +kernel
theorem ends18 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand18,cutMask18,linkMask18)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape18] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  change (fourth [6, 6, 6, 1, 6, -1, -6, -1, -1, -6] 28 && fifth [6, 6, 6, 1, 6, -1, -6, -1, -1, -6] 28) = true at ht
  exact False.elim (Bool.false_ne_true (tail14_1.2.symm.trans ht))

#print axioms ends18
end AK3.FactorLower.Shortlist
