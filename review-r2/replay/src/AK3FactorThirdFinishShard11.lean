import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard11
import AK3FactorShortlistTail09
import AK3FactorShortlistTail10
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape11 :
    cutBucketRemaining (fuseBucket (cand11,cutMask11,linkMask11)) = [([-1, -6, -1, 6, 1, -6, -1, 6, 1, 1], 28), ([-6, -6, -6, 1, 1, -6, 1, 6, 1, 1], 28), ([1, 1, -6, -6, -6, -6, 1, 6, 1, 1], 22), ([6, 1, -6, -6, -6, -1, 6, 6, 1, 1], 4), ([6, 1, 6, 6, 6, -1, 6, 6, 1, 1], 28)] := by decide +kernel
theorem ends11 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand11,cutMask11,linkMask11)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape11] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz|hz
  · subst z
    change (fourth [-1, -6, -1, 6, 1, -6, -1, 6, 1, 1] 28 && fifth [-1, -6, -1, 6, 1, -6, -1, 6, 1, 1] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail09_1.2.symm.trans ht))
  · subst z
    change (fourth [-6, -6, -6, 1, 1, -6, 1, 6, 1, 1] 28 && fifth [-6, -6, -6, 1, 1, -6, 1, 6, 1, 1] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail09_2.2.symm.trans ht))
  · subst z
    change (fourth [1, 1, -6, -6, -6, -6, 1, 6, 1, 1] 22 && fifth [1, 1, -6, -6, -6, -6, 1, 6, 1, 1] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail09_3.2.symm.trans ht))
  · subst z
    change (fourth [6, 1, -6, -6, -6, -1, 6, 6, 1, 1] 4 && fifth [6, 1, -6, -6, -6, -1, 6, 6, 1, 1] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail09_4.2.symm.trans ht))
  · subst z
    change (fourth [6, 1, 6, 6, 6, -1, 6, 6, 1, 1] 28 && fifth [6, 1, 6, 6, 6, -1, 6, 6, 1, 1] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail10_0.2.symm.trans ht))

#print axioms ends11
end AK3.FactorLower.Shortlist
