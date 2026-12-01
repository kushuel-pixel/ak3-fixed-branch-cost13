import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard31
import AK3FactorShortlistTail01
import AK3FactorShortlistTail23
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape31 :
    cutBucketRemaining (fuseBucket (cand31,cutMask31,linkMask31)) = [([-6, -1, -1, -6, -6, -1, -1, -6, 1, 6], 28), ([1, 1, 1, -6, 1, 6, -1, -6, 1, 6], 10), ([-1, -1, -1, -6, 1, 6, 1, -6, 1, 6], 22), ([-6, -1, -1, -6, -6, -6, 1, 6], 22)] := by decide +kernel
theorem ends31 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand31,cutMask31,linkMask31)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape31] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz
  · subst z
    change (fourth [-6, -1, -1, -6, -6, -1, -1, -6, 1, 6] 28 && fifth [-6, -1, -1, -6, -6, -1, -1, -6, 1, 6] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail23_0.2.symm.trans ht))
  · subst z
    change (fourth [1, 1, 1, -6, 1, 6, -1, -6, 1, 6] 10 && fifth [1, 1, 1, -6, 1, 6, -1, -6, 1, 6] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail23_1.2.symm.trans ht))
  · subst z
    change (fourth [-1, -1, -1, -6, 1, 6, 1, -6, 1, 6] 22 && fifth [-1, -1, -1, -6, 1, 6, 1, -6, 1, 6] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail23_2.2.symm.trans ht))
  · subst z
    change (fourth [-6, -1, -1, -6, -6, -6, 1, 6] 22 && fifth [-6, -1, -1, -6, -6, -6, 1, 6] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail01_3.2.symm.trans ht))

#print axioms ends31
end AK3.FactorLower.Shortlist
