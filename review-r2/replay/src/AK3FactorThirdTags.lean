import AK3FactorThirdCut
import AK3FactorThirdCutData
namespace AK3.FactorLower.Shortlist
open AK3.FactorWitness
set_option maxRecDepth 35000
set_option maxHeartbeats 0

def tag (a : Code) : Nat := slot classTags a.val

theorem tag_invariant (k a : Code) : tag (conjugateCode k a) = tag a := by
  revert a
  fin_cases k <;> decide +kernel

def rejects (w : List Int) (r : Nat) : Bool :=
  let (l,z) := products (readPairs w r gates2 roots2)
  tag l != tag (packedOps.inv z)

theorem rejects_sound (w : List Int) (r : Nat) (h : rejects w r = true) : third w r = false := by
  apply third_rejects_products
  unfold rejects at h
  unfold conjugacyCheck
  generalize products (readPairs w r gates2 roots2) = q at h ⊢
  rcases q with ⟨l,z⟩
  have neq : tag l ≠ tag (packedOps.inv z) := by simpa only [bne_iff_ne] using h
  apply Bool.eq_false_iff.mpr
  intro hp
  obtain ⟨k,hk0,hk⟩ := List.any_eq_true.mp hp
  have he : conjugateCode (code k) l = packedOps.inv z := beq_iff_eq.mp hk
  exact neq ((tag_invariant (code k) l).symm.trans (congrArg tag he))

#print axioms rejects_sound
end AK3.FactorLower.Shortlist
