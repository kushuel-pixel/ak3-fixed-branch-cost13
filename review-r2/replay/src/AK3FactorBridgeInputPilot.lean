import AK3FactorBridgeSemShape
import AK3FactorBridgeInputReduced
import AK3FactorBridgeReceiptCheck
namespace AK3.FactorBridge
open AK3.FactorWitness AK3.FactorLower
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2100000

private theorem actual_receipt :
    takeRow lowIds (routeAt 0 0) receipt0_00 = some (archivedAt 0 0,[]) := by
  decide +kernel

private theorem terms_check {xs : List Term}
    (ok : xs.all (fun q => decide (q.1 < 60)) = true) :
    termLiterals xs := by
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp ok q hq)

private def pilotIndex : Nat := ((cycleRows[0]?.getD [])[0]?.getD badId)

theorem pilot_sem_coefficients (w : List Signed) :
    let env := packedEnv (reducedInput w) (packedPower w)
    let p := idRow lowIds (route pilotIndex)
    (nodeEval env p.1,nodeEval env p.2) =
      coeffPair (liftedInput w) (regPerm env lowIds) pilotIndex := by
  let env := packedEnv (reducedInput w) (packedPower w)
  let r := route pilotIndex
  have le : r.edge < 60 := by decide +kernel
  have ll : termLiterals r.left := terms_check (by decide +kernel)
  have rl : termLiterals r.right := terms_check (by decide +kernel)
  have pl : termLiterals (pre r) := terms_check (by decide +kernel)
  have ml : (mid r).1 < 60 := by decide +kernel
  have ht : shape pilotIndex = true := by decide +kernel
  have hc : (route pilotIndex).cross ≠ 8 := by decide +kernel
  have hcheck : takeRow lowIds r receipt0_00 = some (archivedAt 0 0,[]) := actual_receipt
  have hp := follow_row every_reverse lowIds r (archivedAt 0 0) receipt0_00 [] hcheck
  change (nodeEval env (idRow lowIds r).1,nodeEval env (idRow lowIds r).2) = _
  rw [← hp]
  have h := sem_row every_reverse env (liftedInput w) (reduced_input_leaves w)
    lowIds r le ll rl pl ml (archivedAt 0 0) receipt0_00 [] hcheck
  exact h.trans (semanticRow_cycle _ _ pilotIndex ht hc)

#print axioms pilot_sem_coefficients
end
end AK3.FactorBridge
