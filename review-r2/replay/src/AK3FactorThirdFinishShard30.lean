import AK3FactorThirdLinkBatch
import AK3FactorThirdLinkData
import AK3FactorDfaCandidateShard30
import AK3FactorShortlistTail20
import AK3FactorShortlistTail21
import AK3FactorShortlistTail22
namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
private theorem shape30 :
    cutBucketRemaining (fuseBucket (cand30,cutMask30,linkMask30)) = [([1, 1, -6, -6, -6, -6, 1, 1, 1, 6], 22), ([1, -6, -1, -6, -6, -1, -6, 1, 1, 6], 4), ([1, -6, -1, -6, -6, -1, -6, 1, 1, 6], 10), ([1, -6, -1, -6, -6, -1, -6, 1, 1, 6], 16), ([1, -6, -1, -6, -6, -1, -6, 1, 1, 6], 22), ([1, -6, -1, -6, -6, -1, -6, 1, 1, 6], 28), ([-1, -1, -6, -1, 6, -1, -6, 1, 1, 6], 10), ([1, 6, 6, 6, 1, 1, -6, 1, 1, 6], 22), ([1, 6, 6, 6, 1, 1, -6, 1, 1, 6], 28), ([-1, -6, -1, -1, -6, -6, -6, 1, 1, 6], 4), ([-1, -6, -1, -1, -6, -6, -6, 1, 1, 6], 16), ([6, -1, -6, -6, -6, 1, 6, 1, 1, 6], 22)] := by decide +kernel
theorem ends30 (z : List Int × Nat)
    (hz : z ∈ cutBucketRemaining (fuseBucket (cand30,cutMask30,linkMask30)))
    (ht : (fourth z.1 z.2 && fifth z.1 z.2) = true) : z = (survivingSkeleton,4) := by
  rw [shape30] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz
  · subst z
    change (fourth [1, 1, -6, -6, -6, -6, 1, 1, 1, 6] 22 && fifth [1, 1, -6, -6, -6, -6, 1, 1, 1, 6] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail20_3.2.symm.trans ht))
  · subst z
    change (fourth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 4 && fifth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail20_4.2.symm.trans ht))
  · subst z
    change (fourth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 10 && fifth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail21_0.2.symm.trans ht))
  · subst z
    change (fourth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 16 && fifth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail21_1.2.symm.trans ht))
  · subst z
    change (fourth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 22 && fifth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail21_2.2.symm.trans ht))
  · subst z
    change (fourth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 28 && fifth [1, -6, -1, -6, -6, -1, -6, 1, 1, 6] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail21_3.2.symm.trans ht))
  · subst z
    change (fourth [-1, -1, -6, -1, 6, -1, -6, 1, 1, 6] 10 && fifth [-1, -1, -6, -1, 6, -1, -6, 1, 1, 6] 10) = true at ht
    exact False.elim (Bool.false_ne_true (tail21_4.2.symm.trans ht))
  · subst z
    change (fourth [1, 6, 6, 6, 1, 1, -6, 1, 1, 6] 22 && fifth [1, 6, 6, 6, 1, 1, -6, 1, 1, 6] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail22_0.2.symm.trans ht))
  · subst z
    change (fourth [1, 6, 6, 6, 1, 1, -6, 1, 1, 6] 28 && fifth [1, 6, 6, 6, 1, 1, -6, 1, 1, 6] 28) = true at ht
    exact False.elim (Bool.false_ne_true (tail22_1.2.symm.trans ht))
  · subst z
    change (fourth [-1, -6, -1, -1, -6, -6, -6, 1, 1, 6] 4 && fifth [-1, -6, -1, -1, -6, -6, -6, 1, 1, 6] 4) = true at ht
    exact False.elim (Bool.false_ne_true (tail22_2.2.symm.trans ht))
  · subst z
    change (fourth [-1, -6, -1, -1, -6, -6, -6, 1, 1, 6] 16 && fifth [-1, -6, -1, -1, -6, -6, -6, 1, 1, 6] 16) = true at ht
    exact False.elim (Bool.false_ne_true (tail22_3.2.symm.trans ht))
  · subst z
    change (fourth [6, -1, -6, -6, -6, 1, 6, 1, 1, 6] 22 && fifth [6, -1, -6, -6, -6, 1, 6, 1, 1, 6] 22) = true at ht
    exact False.elim (Bool.false_ne_true (tail22_4.2.symm.trans ht))

#print axioms ends30
end AK3.FactorLower.Shortlist
