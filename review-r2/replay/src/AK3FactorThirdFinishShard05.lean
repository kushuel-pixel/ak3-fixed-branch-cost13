import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard05
import AK3FactorShortlistTail05
import AK3FactorShortlistTail06
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape05 :
    cutBucketRemaining (fuseBucket (cand05,cutMask05,linkMask05)) = [([1, 6, 6, -1, 6, -1, -6, -6, -6, -1], 16), ([1, 6, 6, -1, 6, -1, -6, -6, -6, -1], 22), ([1, -6, 1, 6, 1, 1, -6, -6, -6, -1], 22), ([1, 1, -6, -6, -6, 1, -6, -6, -6, -1], 28), ([6, 6, 1, 1, 6, 1, -6, -6, -6, -1], 10)] := by decide +kernel
theorem ends05 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand05,cutMask05,linkMask05)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape05] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz|hz
  · subst z
    change (fourth [1, 6, 6, -1, 6, -1, -6, -6, -6, -1] 16 && fifth [1, 6, 6, -1, 6, -1, -6, -6, -6, -1] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail05_1.2.symm.trans ht))
  · subst z
    change (fourth [1, 6, 6, -1, 6, -1, -6, -6, -6, -1] 22 && fifth [1, 6, 6, -1, 6, -1, -6, -6, -6, -1] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail05_2.2.symm.trans ht))
  · subst z
    change (fourth [1, -6, 1, 6, 1, 1, -6, -6, -6, -1] 22 && fifth [1, -6, 1, 6, 1, 1, -6, -6, -6, -1] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail05_3.2.symm.trans ht))
  · subst z
    change (fourth [1, 1, -6, -6, -6, 1, -6, -6, -6, -1] 28 && fifth [1, 1, -6, -6, -6, 1, -6, -6, -6, -1] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail05_4.2.symm.trans ht))
  · subst z
    change (fourth [6, 6, 1, 1, 6, 1, -6, -6, -6, -1] 10 && fifth [6, 6, 1, 1, 6, 1, -6, -6, -6, -1] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail06_0.2.symm.trans ht))

#print axioms ends05
end AK3.FactorLower.Shortlist
