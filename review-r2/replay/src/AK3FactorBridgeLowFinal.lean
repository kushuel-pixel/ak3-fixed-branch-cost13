import AK3FactorBridgeLowAgreement
import AK3FactorBridgeLowReceiptDone
namespace AK3.FactorBridge
open AK3.LabelReplay.Grounding AK3.FactorLower
noncomputable section

/-- Every stored auxiliary register is forced by the original equation.
    The 86 certificates validate recurrence outputs, not assumptions on d. -/
theorem original_forces_all_low_registers (j : ℤ) (d : B) (w : List Signed)
    (sol : compareZ j d = target (liftedInput w)) :
    lowCorrect d bridgeRouteCount
      (regPerm (packedEnv (reducedInput w) (packedPower w)) lowIds) :=
  verified_lows_imply_correct j d _ sol _ (reduced_input_leaves w)
    bridgeRouteCount (Nat.le_refl _) all_checked_lows

#print axioms original_forces_all_low_registers
end
end AK3.FactorBridge
