import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard12
import AK3FactorShortlistTail00
import AK3FactorShortlistTail10
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape12 :
    cutBucketRemaining (fuseBucket (cand12,cutMask12,linkMask12)) = [([6, 1, -6, -6, -1, -1, -1, -1, -6, 1], 22), ([1, 1, 1, 1, 6, -1, -1, -1, -6, 1], 16), ([-1, 6, -1, 6, -1, -1, -6, 1], 10), ([-6, -1, -6, -1, -6, -1, -6, -1, -6, 1], 22), ([1, 6, 1, 1, 6, -1, -6, -1, -6, 1], 4)] := by decide +kernel
theorem ends12 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand12,cutMask12,linkMask12)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape12] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz|hz
  · subst z
    change (fourth [6, 1, -6, -6, -1, -1, -1, -1, -6, 1] 22 && fifth [6, 1, -6, -6, -1, -1, -1, -1, -6, 1] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail10_1.2.symm.trans ht))
  · subst z
    change (fourth [1, 1, 1, 1, 6, -1, -1, -1, -6, 1] 16 && fifth [1, 1, 1, 1, 6, -1, -1, -1, -6, 1] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail10_2.2.symm.trans ht))
  · subst z
    change (fourth [-1, 6, -1, 6, -1, -1, -6, 1] 10 && fifth [-1, 6, -1, 6, -1, -1, -6, 1] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail00_3.2.symm.trans ht))
  · subst z
    change (fourth [-6, -1, -6, -1, -6, -1, -6, -1, -6, 1] 22 && fifth [-6, -1, -6, -1, -6, -1, -6, -1, -6, 1] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail10_3.2.symm.trans ht))
  · subst z
    change (fourth [1, 6, 1, 1, 6, -1, -6, -1, -6, 1] 4 && fifth [1, 6, 1, 1, 6, -1, -6, -1, -6, 1] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail10_4.2.symm.trans ht))

#print axioms ends12
end AK3.FactorLower.Shortlist
