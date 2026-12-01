import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard33
import AK3FactorShortlistTail01
import AK3FactorShortlistTail24
import AK3FactorShortlistTail25
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape33 :
    cutBucketRemaining (fuseBucket (cand33,cutMask33,linkMask33)) = [([6, -1, -1, 6, 1, -6, -1, -1, 6, 6], 10), ([1, 6, 1, 1, 6, 6, -1, -1, 6, 6], 16), ([6, 6, -1, -6, 1, -6, -6, -1, 6, 6], 16), ([6, 6, -1, -6, 1, -6, -6, -1, 6, 6], 22), ([-1, 6, 1, -6, -6, -1, 6, 6], 28), ([1, 1, 6, 1, -6, -6, -6, -1, 6, 6], 16)] := by decide +kernel
theorem ends33 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand33,cutMask33,linkMask33)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape33] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz|hz|hz
  · subst z
    change (fourth [6, -1, -1, 6, 1, -6, -1, -1, 6, 6] 10 && fifth [6, -1, -1, 6, 1, -6, -1, -1, 6, 6] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail24_3.2.symm.trans ht))
  · subst z
    change (fourth [1, 6, 1, 1, 6, 6, -1, -1, 6, 6] 16 && fifth [1, 6, 1, 1, 6, 6, -1, -1, 6, 6] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail24_4.2.symm.trans ht))
  · subst z
    change (fourth [6, 6, -1, -6, 1, -6, -6, -1, 6, 6] 16 && fifth [6, 6, -1, -6, 1, -6, -6, -1, 6, 6] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail25_0.2.symm.trans ht))
  · subst z
    change (fourth [6, 6, -1, -6, 1, -6, -6, -1, 6, 6] 22 && fifth [6, 6, -1, -6, 1, -6, -6, -1, 6, 6] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail25_1.2.symm.trans ht))
  · subst z
    change (fourth [-1, 6, 1, -6, -6, -1, 6, 6] 28 && fifth [-1, 6, 1, -6, -6, -1, 6, 6] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail01_4.2.symm.trans ht))
  · subst z
    change (fourth [1, 1, 6, 1, -6, -6, -6, -1, 6, 6] 16 && fifth [1, 1, 6, 1, -6, -6, -6, -1, 6, 6] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail25_2.2.symm.trans ht))

#print axioms ends33
end AK3.FactorLower.Shortlist
