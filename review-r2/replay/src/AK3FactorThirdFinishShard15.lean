import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard15
import AK3FactorShortlistTail11
import AK3FactorShortlistTail12
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape15 :
    cutBucketRemaining (fuseBucket (cand15,cutMask15,linkMask15)) = [([-6, -6, -6, 1, 6, 6, -1, -1, 6, 1], 22), ([-6, 1, 1, 6, 1, 1, -6, -1, 6, 1], 16), ([-1, 6, -1, 6, 1, -6, -6, -1, 6, 1], 10)] := by decide +kernel
theorem ends15 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand15,cutMask15,linkMask15)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape15] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz
  · subst z
    change (fourth [-6, -6, -6, 1, 6, 6, -1, -1, 6, 1] 22 && fifth [-6, -6, -6, 1, 6, 6, -1, -1, 6, 1] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail11_4.2.symm.trans ht))
  · subst z
    change (fourth [-6, 1, 1, 6, 1, 1, -6, -1, 6, 1] 16 && fifth [-6, 1, 1, 6, 1, 1, -6, -1, 6, 1] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail12_0.2.symm.trans ht))
  · subst z
    change (fourth [-1, 6, -1, 6, 1, -6, -6, -1, 6, 1] 10 && fifth [-1, 6, -1, 6, 1, -6, -6, -1, 6, 1] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail12_1.2.symm.trans ht))

#print axioms ends15
end AK3.FactorLower.Shortlist
