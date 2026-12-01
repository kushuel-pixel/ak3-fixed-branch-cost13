import AK3FactorBridgeInputPilot
namespace AK3.FactorBridge
open AK3.FactorWitness AK3.FactorLower AK3.LabelReplay.Grounding
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def cycleAt0 (j : Nat) : Nat := ((cycleRows[0]?.getD [])[j]?.getD badId)

private def cert0 : Nat → List Nat
  | 0 => receipt0_00 | 1 => receipt0_01 | 2 => receipt0_02 | 3 => receipt0_03 | _ => []

private def lits (r : Route) : Bool :=
  decide (r.edge < 60 ∧ (mid r).1 < 60) &&
    r.left.all (fun q => decide (q.1 < 60)) &&
    r.right.all (fun q => decide (q.1 < 60)) &&
    (pre r).all (fun q => decide (q.1 < 60))

private theorem certAt0 (j : Nat) (hj : j < 4) :
    takeRow lowIds (route (cycleAt0 j)) (cert0 j) = some (archivedAt 0 j,[]) := by
  interval_cases j <;> decide +kernel

private theorem shapeAt0 (j : Nat) (hj : j < 4) :
    shape (cycleAt0 j) = true ∧ (route (cycleAt0 j)).cross ≠ 8 ∧
      lits (route (cycleAt0 j)) = true := by
  interval_cases j <;> decide +kernel

private theorem lit_sound {xs : List Term}
    (ok : xs.all (fun q => decide (q.1 < 60)) = true) :
    termLiterals xs := by
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp ok q hq)

theorem first_plan_row_permutations (w : List Signed) (j : Nat) (hj : j < 4) :
    let env := packedEnv (reducedInput w) (packedPower w)
    let p := idRow lowIds (route (cycleAt0 j))
    (nodeEval env p.1,nodeEval env p.2) =
      coeffPair (liftedInput w) (regPerm env lowIds) (cycleAt0 j) := by
  let env := packedEnv (reducedInput w) (packedPower w)
  let r := route (cycleAt0 j)
  obtain ⟨hs,hc,hl⟩ := shapeAt0 j hj
  change lits r = true at hl
  simp only [lits,Bool.and_eq_true,decide_eq_true_eq] at hl
  have ck := certAt0 j hj
  have hp := follow_row every_reverse lowIds r (archivedAt 0 j) (cert0 j) [] ck
  change (nodeEval env (idRow lowIds r).1,nodeEval env (idRow lowIds r).2) = _
  rw [← hp]
  have h := sem_row every_reverse env (liftedInput w) (reduced_input_leaves w)
    lowIds r hl.1.1.1.1 (lit_sound hl.1.1.2) (lit_sound hl.1.2) (lit_sound hl.2)
    hl.1.1.1.2 (archivedAt 0 j) (cert0 j) [] ck
  exact h.trans (semanticRow_cycle _ _ (cycleAt0 j) hs hc)

/-- Entire first inspection, with the stored auxiliary registers decoded. -/
theorem first_plan_decoded_coefficients (w : List Signed) :
    let env := packedEnv (reducedInput w) (packedPower w)
    AK3.FactorLower.decodedPairs (Shortlist.readPairs (reducedInput w) (packedPower w)
       (oldCode 0).1 (oldCode 0).2.1) =
      (cycleRows[0]?.getD []).map (fun i =>
        coeffPair (liftedInput w) (regPerm env lowIds) i) := by
  dsimp only
  rw [packed_pairs_to_new_ids (reducedInput w) (packedPower w) 0 (by decide)]
  unfold evalPairs newRoots
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  obtain ⟨j,hj,hji⟩ := List.mem_iff_getElem.mp hi
  have len : (cycleRows[0]?.getD []).length = 4 := by decide +kernel
  have hj4 : j < 4 := by omega
  have hidx : cycleAt0 j = i := by
    unfold cycleAt0
    rw [List.getElem?_eq_getElem hj]
    exact hji
  have h := first_plan_row_permutations w j hj4
  rw [hidx] at h
  exact h

#print axioms first_plan_decoded_coefficients
#print axioms first_plan_row_permutations
end
end AK3.FactorBridge
