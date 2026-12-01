import AK3FactorBridgeLowAgreement
import AK3FactorBridgeLowReceipt000
import AK3FactorBridgeLowReceipt001
import AK3FactorBridgeLowReceipt003
import AK3FactorBridgeLowReceipt005
import AK3FactorBridgeInputFirstPlan
import AK3FactorBridgePackedPeriods
import AK3FactorBridgeLinks

namespace AK3.FactorBridge
open AK3.FactorWitness AK3.FactorLower AK3.LabelReplay.Grounding
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 1600000

private theorem first_low_receipts (i : Nat) (hi : i < 8) (hc : (route i).cross = 8) :
    CheckedLow i := by
  interval_cases i
  · exact lowReceipt000 every_reverse
  · exact lowReceipt001 every_reverse
  · exact ((by decide +kernel : (route 2).cross ≠ 8) hc).elim
  · exact lowReceipt003 every_reverse
  · exact ((by decide +kernel : (route 4).cross ≠ 8) hc).elim
  · exact lowReceipt005 every_reverse
  · exact ((by decide +kernel : (route 6).cross ≠ 8) hc).elim
  · exact ((by decide +kernel : (route 7).cross ≠ 8) hc).elim

def firstPairsFor (w : List Signed) : List (Perm5 × Perm5) :=
  decodedPairs (Shortlist.readPairs (reducedInput w) ((packedPower w)%2)
     Shortlist.gates0 Shortlist.roots0)

def inputRegs (w : List Signed) : Nat → Perm5 :=
  regPerm (packedEnv (reducedInput w) (packedPower w)) lowIds

theorem first_pairs_coefficients (w : List Signed) :
    firstPairsFor w = [2,4,6,7].map (coeffPair (liftedInput w) (inputRegs w)) := by
  unfold firstPairsFor inputRegs
  rw [← first_pairs_mod_two,first_plan_decoded_coefficients]
  rfl

theorem first_solution_equations (j : ℤ) (d : B) (w : List Signed)
    (sol : compareZ j d = target (liftedInput w)) (a b : Nat)
    (ha : a < 8) (hc : (route a).cross ≠ 8) (edge : (a,b) ∈ listedCycleEdges) :
    let c := coeffPair (liftedInput w) (inputRegs w) a
    actualLow d a = c.1 * actualLow d b * c.2 := by
  have h := verified_lows_imply_correct j d _ sol _ (reduced_input_leaves w) 8
    (by decide) first_low_receipts
  exact cycle_solve j d _ sol a b edge (by have e : bridgeRouteCount = 172 := rfl; omega)
    hc _ (fun k hk => h k (by omega))

/-- A solution of the free-group equation must close the actual first test cycle. -/
theorem first_original_return (j : ℤ) (d : B) (w : List Signed)
    (sol : compareZ j d = target (liftedInput w)) :
    Returns (firstPairsFor w) (actualLow d 2) (actualLow d 2) := by
  rw [first_pairs_coefficients]
  refine ⟨actualLow d 4,?_,actualLow d 6,?_,actualLow d 7,?_,actualLow d 2,?_,rfl⟩
  · exact first_solution_equations j d w sol 2 4 (by decide) (by decide +kernel) (by decide +kernel)
  · exact first_solution_equations j d w sol 4 6 (by decide) (by decide +kernel) (by decide +kernel)
  · exact first_solution_equations j d w sol 6 7 (by decide) (by decide +kernel) (by decide +kernel)
  · exact first_solution_equations j d w sol 7 2 (by decide) (by decide +kernel) (by decide +kernel)

theorem first_actual_phase_links (d : B) :
    actualLow d 6 = act 3 * actualLow d 2 * (act 3)⁻¹ ∧
    actualLow d 7 = act 3 * actualLow d 4 * (act 3)⁻¹ := by
  constructor
  · exact all_same_word_links 0 46 3 (by decide +kernel) _
  · exact all_same_word_links 30 62 3 (by decide +kernel) _

#print axioms first_original_return
#print axioms first_actual_phase_links
end
end AK3.FactorBridge
