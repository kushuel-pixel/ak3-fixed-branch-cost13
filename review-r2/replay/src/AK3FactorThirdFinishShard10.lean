import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard10
import AK3FactorShortlistTail00
import AK3FactorShortlistTail08
import AK3FactorShortlistTail09
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape10 :
    cutBucketRemaining (fuseBucket (cand10,cutMask10,linkMask10)) = [([-1, -1, 6, -1, -1, -6, -1, -6, 1, 1], 28), ([-6, -6, 1, 1, 6, 6, 1, -6, 1, 1], 22), ([-1, -6, -1, -1, -6, -6, 1, 1], 28)] := by decide +kernel
theorem ends10 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand10,cutMask10,linkMask10)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape10] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz
  · subst z
    change (fourth [-1, -1, 6, -1, -1, -6, -1, -6, 1, 1] 28 && fifth [-1, -1, 6, -1, -1, -6, -1, -6, 1, 1] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail08_4.2.symm.trans ht))
  · subst z
    change (fourth [-6, -6, 1, 1, 6, 6, 1, -6, 1, 1] 22 && fifth [-6, -6, 1, 1, 6, 6, 1, -6, 1, 1] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail09_0.2.symm.trans ht))
  · subst z
    change (fourth [-1, -6, -1, -1, -6, -6, 1, 1] 28 && fifth [-1, -6, -1, -1, -6, -6, 1, 1] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail00_2.2.symm.trans ht))

#print axioms ends10
end AK3.FactorLower.Shortlist
