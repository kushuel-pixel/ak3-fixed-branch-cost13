import AK3FactorBridgeAllCycleValues
import AK3FactorThirdFinalKernel

namespace AK3.FactorBridge
open AK3.FactorWitness AK3.FactorLower AK3.FactorLower.Shortlist AK3.LabelReplay.Grounding
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

def inputResidue (w : List Signed) : Fin 30 := ⟨packedPower w,packedPower_bound w⟩
def sixthStart : Nat := (cyclesAt 5).headD 0

theorem original_returns_in_sixth (j : ℤ) (d : B) (w : List Signed)
    (sol : compareZ j d = target (liftedInput w)) :
    Returns (actualPairs (reducedInput w) (packedPower w))
      (actualLow d sixthStart) (actualLow d sixthStart) := by
  have h : cyclesAt 5 = sixthStart :: (cyclesAt 5).tail := by decide +kernel
  have r := original_returns_in_all_plans j d w sol 5 sixthStart _ (by decide) h
  change Returns (decodedPairs (planPairs (reducedInput w) (packedPower w)))
    (actualLow d sixthStart) (actualLow d sixthStart) at r
  rwa [plan_sound] at r

/-- Reduction of the budget-11 obstruction to the first five Boolean checks.
    Establishing those checks for every original solution is a separate step. -/
theorem short_solution_not_raw_passes (j : ℤ) (d : B) (w : List Signed)
    (sol : compareZ j d = target (liftedInput w)) (budget : (skeleton w).length ≤ 11) :
    ¬ RawPasses (reducedInput w) (inputResidue w) := by
  intro checks
  have len := (reducedInput_length w).trans budget
  have bad := no_short_return_in_six_plans_kernel (reducedInput w) (inputResidue w)
    len (reducedInput_reduced w) checks (actualLow d sixthStart)
  exact bad (original_returns_in_sixth j d w sol)

#print axioms original_returns_in_sixth
#print axioms short_solution_not_raw_passes
end
end AK3.FactorBridge
