import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard08
import AK3FactorShortlistTail07
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape08 :
    cutBucketRemaining (fuseBucket (cand08,cutMask08,linkMask08)) = [([-6, -6, 1, 6, 6, 6, -1, 6, 6, -1], 22), ([-1, -1, 6, 1, -6, 1, 1, 6, 6, -1], 4), ([6, 1, 1, 1, 6, 6, 6, 6, 6, -1], 28)] := by decide +kernel
theorem ends08 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand08,cutMask08,linkMask08)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape08] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz
  · subst z
    change (fourth [-6, -6, 1, 6, 6, 6, -1, 6, 6, -1] 22 && fifth [-6, -6, 1, 6, 6, 6, -1, 6, 6, -1] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail07_2.2.symm.trans ht))
  · subst z
    rfl
  · subst z
    change (fourth [6, 1, 1, 1, 6, 6, 6, 6, 6, -1] 28 && fifth [6, 1, 1, 1, 6, 6, 6, 6, 6, -1] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail07_4.2.symm.trans ht))

#print axioms ends08
end AK3.FactorLower.Shortlist
