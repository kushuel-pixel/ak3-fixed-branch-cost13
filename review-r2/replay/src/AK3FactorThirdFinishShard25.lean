import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard25
import AK3FactorShortlistTail01
import AK3FactorShortlistTail17
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape25 :
    cutBucketRemaining (fuseBucket (cand25,cutMask25,linkMask25)) = [([-6, 1, -6, -6, -6, 1, -6, -6], 10), ([-6, 1, 6, 1, 1, 6, 6, 1, -6, -6], 16)] := by decide +kernel
theorem ends25 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand25,cutMask25,linkMask25)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape25] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz
  · subst z
    change (fourth [-6, 1, -6, -6, -6, 1, -6, -6] 10 && fifth [-6, 1, -6, -6, -6, 1, -6, -6] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail01_0.2.symm.trans ht))
  · subst z
    change (fourth [-6, 1, 6, 1, 1, 6, 6, 1, -6, -6] 16 && fifth [-6, 1, 6, 1, 1, 6, 6, 1, -6, -6] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail17_2.2.symm.trans ht))

#print axioms ends25
end AK3.FactorLower.Shortlist
