import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard27
import AK3FactorShortlistTail01
import AK3FactorShortlistTail17
import AK3FactorShortlistTail18
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape27 :
    cutBucketRemaining (fuseBucket (cand27,cutMask27,linkMask27)) = [([-6, -1, 6, 1, -6, -1, -1, -1, -1, 6], 4), ([6, -1, 6, 1, 6, -1, -1, -1, -1, 6], 4), ([1, 1, 1, 6, 6, -1, -1, -1, -1, 6], 10), ([6, 6, 6, 1, 1, -6, -1, -1, -1, 6], 16), ([-6, 1, 6, 1, -6, -1, -1, 6], 22), ([6, -1, -1, -6, -1, -6, -6, -1, -1, 6], 28)] := by decide +kernel
theorem ends27 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand27,cutMask27,linkMask27)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape27] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz|hz|hz
  · subst z
    change (fourth [-6, -1, 6, 1, -6, -1, -1, -1, -1, 6] 4 && fifth [-6, -1, 6, 1, -6, -1, -1, -1, -1, 6] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail17_3.2.symm.trans ht))
  · subst z
    change (fourth [6, -1, 6, 1, 6, -1, -1, -1, -1, 6] 4 && fifth [6, -1, 6, 1, 6, -1, -1, -1, -1, 6] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail17_4.2.symm.trans ht))
  · subst z
    change (fourth [1, 1, 1, 6, 6, -1, -1, -1, -1, 6] 10 && fifth [1, 1, 1, 6, 6, -1, -1, -1, -1, 6] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail18_0.2.symm.trans ht))
  · subst z
    change (fourth [6, 6, 6, 1, 1, -6, -1, -1, -1, 6] 16 && fifth [6, 6, 6, 1, 1, -6, -1, -1, -1, 6] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail18_1.2.symm.trans ht))
  · subst z
    change (fourth [-6, 1, 6, 1, -6, -1, -1, 6] 22 && fifth [-6, 1, 6, 1, -6, -1, -1, 6] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail01_1.2.symm.trans ht))
  · subst z
    change (fourth [6, -1, -1, -6, -1, -6, -6, -1, -1, 6] 28 && fifth [6, -1, -1, -6, -1, -6, -6, -1, -1, 6] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail18_2.2.symm.trans ht))

#print axioms ends27
end AK3.FactorLower.Shortlist
