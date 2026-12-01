import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard07
import AK3FactorShortlistTail00
import AK3FactorShortlistTail06
import AK3FactorShortlistTail07
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape07 :
    cutBucketRemaining (fuseBucket (cand07,cutMask07,linkMask07)) = [([-1, -1, -1, -1, -6, 1, 6, -1], 4), ([-1, 6, 1, 6, -1, -6, -6, 1, 6, -1], 4), ([-6, -1, -6, 1, 6, -1, 6, 1, 6, -1], 4), ([6, 1, -6, 1, 6, 1, 6, 1, 6, -1], 10)] := by decide +kernel
theorem ends07 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand07,cutMask07,linkMask07)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape07] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz
  · subst z
    change (fourth [-1, -1, -1, -1, -6, 1, 6, -1] 4 && fifth [-1, -1, -1, -1, -6, 1, 6, -1] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail00_1.2.symm.trans ht))
  · subst z
    change (fourth [-1, 6, 1, 6, -1, -6, -6, 1, 6, -1] 4 && fifth [-1, 6, 1, 6, -1, -6, -6, 1, 6, -1] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail06_4.2.symm.trans ht))
  · subst z
    change (fourth [-6, -1, -6, 1, 6, -1, 6, 1, 6, -1] 4 && fifth [-6, -1, -6, 1, 6, -1, 6, 1, 6, -1] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail07_0.2.symm.trans ht))
  · subst z
    change (fourth [6, 1, -6, 1, 6, 1, 6, 1, 6, -1] 10 && fifth [6, 1, -6, 1, 6, 1, 6, 1, 6, -1] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail07_1.2.symm.trans ht))

#print axioms ends07
end AK3.FactorLower.Shortlist
