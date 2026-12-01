import AK3FactorShortlistFastSound
import AK3FactorShortlistPeriods

namespace AK3.FactorLower.Shortlist
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

/-- The five explicit checks, all run at the same residue. -/
def RawPasses (w : List Int) (r : Fin 30) : Prop :=
  test w r.val gates0 roots0 links0 = true ∧
  test w r.val gates1 roots1 links1 = true ∧
  test w r.val gates2 roots2 links2 = true ∧
  test w r.val gates3 roots3 links3 = true ∧
  test w r.val gates4 roots4 links4 = true

theorem raw_passes_unique_from_fast
    (cert : allWords fastWord [] 11 = true)
    (w : List Int) (r : Fin 30) (len : w.length ≤ 11) (red : Reduced w) :
    RawPasses w r ↔ w = survivingSkeleton ∧ r.val = 4 := by
  have h := unique_from_tree ((allWordsFast [] 11).trans cert) w r.val len red
  have h₁ := first_eq_full w r
  have h₂ := second_eq_full w r
  unfold Passes at h
  rw [h₁,h₂] at h
  simpa only [r.isLt,true_and,third,fourth,fifth,RawPasses] using h

#print axioms raw_passes_unique_from_fast
end AK3.FactorLower.Shortlist
