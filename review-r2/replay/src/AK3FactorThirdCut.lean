import AK3FactorDfaBounded
import AK3FactorShortlistFastSound

namespace AK3.FactorLower.Shortlist
open AK3.FactorWitness
set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def conjugacyCheck (ps : List (Code × Code)) : Bool :=
  let (l,r) := products ps
  let rinv := packedOps.inv r
  (List.range 60).any (fun k => conjugateCode (code k) l == rinv)

theorem third_requires_products (w : List Int) (r : Nat) (h : third w r = true) :
    conjugacyCheck (readPairs w r gates2 roots2) = true := by
  simp only [third,test,testPairs,Bool.and_eq_true] at h
  exact h.1

/-- If the two products fail the conjugacy test then no walk check is needed. -/
theorem third_rejects_products (w : List Int) (r : Nat)
    (h : conjugacyCheck (readPairs w r gates2 roots2) = false) : third w r = false := by
  cases hv : third w r
  · rfl
  · have ht := third_requires_products w r hv
    rw [h] at ht
    contradiction

#print axioms third_rejects_products
end AK3.FactorLower.Shortlist
