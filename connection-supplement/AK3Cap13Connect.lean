import AK3Cap13PackDone
import AK3PhiInjective
import AK3ThirdTwistBase

namespace AK3.Cap13Connect
open AK3.LabelReplay AK3.LabelReplay.Grounding
open AK3.LabelReplay.Grounding.EndoLimit AK3.LabelReplay.Grounding.Schreier.Integer
open AK3.FactorBridge
noncomputable section

set_option maxHeartbeats 1000000

def shortestFirst : B := readGroup gen [-1,2,3,4,5,6]
def edgeEB : B := denote gen 0 edgeE

private theorem shortDelta_value (j : Int) :
    phiZ j shortDelta = edgeEB⁻¹ * twistConj (phiZ j) edgeRB shortestFirst := by
  have val : edgeEB⁻¹ * shortestFirst * edgeRB = readGroup gen [-5,6,2,3,4,5] := by
    decide +kernel
  have decomp : shortDelta = readGroup gen [-4,5,1,2,3,4] * shortestFirst⁻¹ := by
    decide +kernel
  rw [decomp, map_mul, map_inv]
  have shifted :
      phiZ j (readGroup gen [-4,5,1,2,3,4]) = readGroup gen [-5,6,2,3,4,5] := by
    simp only [readGroup, signed, map_mul, map_one]
    change (phiZ j (gen 4))⁻¹ * (phiZ j (gen 5) *
       (phiZ j (gen 1) * (phiZ j (gen 2) * (phiZ j (gen 3) * (phiZ j (gen 4) * 1))))) =
       (gen 5)⁻¹ * (gen 6 * (gen 2 * (gen 3 * (gen 4 * (gen 5 * 1)))))
    simp only [phiZ_shift j _ (by decide : 1 ≤ 1) (by decide : 1 < 8),
      phiZ_shift j 2 (by decide) (by decide), phiZ_shift j 3 (by decide) (by decide),
      phiZ_shift j 4 (by decide) (by decide), phiZ_shift j 5 (by decide) (by decide)]
  rw [shifted, ← val]
  simp only [twistConj, mul_assoc]

/-- For this fixed first variable, the other two, of arbitrary length, enter
only through their twisted difference, taken in the image of the shift. -/
theorem fixed_first_iff_difference (j : Int) (b c : B) :
    FourTwist (phiZ j) edgeRB edgeEB shortestFirst b c ↔
    phiZ j shortDelta = phiZ j (twistConj (phiZ j) edgeRB c *
        (twistConj (phiZ j) edgeRB b)⁻¹) := by
  rw [shortDelta_value, map_mul, map_inv]
  constructor
  · intro h
    simp only [FourTwist] at h
    have H := congrArg (fun z : B => edgeEB⁻¹ * z *
      (phiZ j (twistConj (phiZ j) edgeRB b))⁻¹) h
    group at H
    simpa only [zpow_neg_one] using H
  · intro h
    unfold FourTwist
    have H := congrArg (fun z : B => edgeEB * z *
      phiZ j (twistConj (phiZ j) edgeRB b)) h
    group at H
    exact H


/-- Lower bound on the supported witness in the fixed-first branch. -/
theorem fixed_witness_requires_cost13 (j : Int) (b c : B) (w : List AK3.FactorLower.Signed)
    (hw : liftedInput w = b⁻¹)
    (H : FourTwist (phiZ j) edgeRB edgeEB shortestFirst b c) :
    13 ≤ (reducedInput w).length := by
  have e := AK3.PhiSplit.phiZ_injective j ((fixed_first_iff_difference j b c).mp H)
  have he : shortDelta = b * (compareZ j (b⁻¹*c))⁻¹ * b⁻¹ := by
    rw [e]
    simp only [twistConj, compareZ, map_mul, map_inv]
    group
  apply AK3.Cost13.Batch.original_requires_cost13_kernel j (b⁻¹*c) w
  rw [hw]
  unfold target
  rw [he]
  group

#print axioms fixed_witness_requires_cost13
end
end AK3.Cap13Connect
