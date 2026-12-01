import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard02
import AK3FactorShortlistTail00
import AK3FactorShortlistTail03
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape02 :
    cutBucketRemaining (fuseBucket (cand02,cutMask02,linkMask02)) = [([6, 6, 6, -1, -1, -6, 1, 6, -1, -1], 22), ([-1, -6, 1, 6, 1, -6, 1, 6, -1, -1], 4), ([-1, -6, 1, 6, 1, -6, 1, 6, -1, -1], 10), ([6, 1, 6, -1, 6, 6, -1, -1], 28), ([-6, 1, 1, 6, -1, 6, 6, 6, -1, -1], 4)] := by decide +kernel
theorem ends02 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand02,cutMask02,linkMask02)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape02] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz|hz
  · subst z
    change (fourth [6, 6, 6, -1, -1, -6, 1, 6, -1, -1] 22 && fifth [6, 6, 6, -1, -1, -6, 1, 6, -1, -1] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail03_0.2.symm.trans ht))
  · subst z
    change (fourth [-1, -6, 1, 6, 1, -6, 1, 6, -1, -1] 4 && fifth [-1, -6, 1, 6, 1, -6, 1, 6, -1, -1] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail03_1.2.symm.trans ht))
  · subst z
    change (fourth [-1, -6, 1, 6, 1, -6, 1, 6, -1, -1] 10 && fifth [-1, -6, 1, 6, 1, -6, 1, 6, -1, -1] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail03_2.2.symm.trans ht))
  · subst z
    change (fourth [6, 1, 6, -1, 6, 6, -1, -1] 28 && fifth [6, 1, 6, -1, 6, 6, -1, -1] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail00_0.2.symm.trans ht))
  · subst z
    change (fourth [-6, 1, 1, 6, -1, 6, 6, 6, -1, -1] 4 && fifth [-6, 1, 1, 6, -1, 6, 6, 6, -1, -1] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail03_3.2.symm.trans ht))

#print axioms ends02
end AK3.FactorLower.Shortlist
