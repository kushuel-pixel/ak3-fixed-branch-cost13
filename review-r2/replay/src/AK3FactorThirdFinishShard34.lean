import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard34
import AK3FactorShortlistTail25
import AK3FactorShortlistTail26
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape34 :
    cutBucketRemaining (fuseBucket (cand34,cutMask34,linkMask34)) = [([1, 1, -6, -6, 1, -6, 1, 1, 6, 6], 4), ([-6, -1, -6, 1, -6, -6, 1, 1, 6, 6], 22), ([1, -6, 1, -6, 1, 1, -6, 1, 6, 6], 16), ([-6, -6, 1, 6, 1, 6, 6, 1, 6, 6], 4)] := by decide +kernel
theorem ends34 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand34,cutMask34,linkMask34)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape34] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz
  · subst z
    change (fourth [1, 1, -6, -6, 1, -6, 1, 1, 6, 6] 4 && fifth [1, 1, -6, -6, 1, -6, 1, 1, 6, 6] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail25_3.2.symm.trans ht))
  · subst z
    change (fourth [-6, -1, -6, 1, -6, -6, 1, 1, 6, 6] 22 && fifth [-6, -1, -6, 1, -6, -6, 1, 1, 6, 6] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail25_4.2.symm.trans ht))
  · subst z
    change (fourth [1, -6, 1, -6, 1, 1, -6, 1, 6, 6] 16 && fifth [1, -6, 1, -6, 1, 1, -6, 1, 6, 6] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail26_0.2.symm.trans ht))
  · subst z
    change (fourth [-6, -6, 1, 6, 1, 6, 6, 1, 6, 6] 4 && fifth [-6, -6, 1, 6, 1, 6, 6, 1, 6, 6] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail26_1.2.symm.trans ht))

#print axioms ends34
end AK3.FactorLower.Shortlist
