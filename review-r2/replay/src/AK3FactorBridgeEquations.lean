import AK3FactorBridgeTermSound
import AK3FactorBridgeRouteDone

namespace AK3.FactorBridge
open AK3.FactorWitness
open AK3.LabelReplay.Grounding AK3.LabelReplay.Grounding.EndoLimit
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem low_cert (j : Nat) (hj : j < 18) :
    inspectSlice (10*j) (if j=17 then 2 else 10) = true := by
  interval_cases j
  · exact low00
  · exact low01
  · exact low02
  · exact low03
  · exact low04
  · exact low05
  · exact low06
  · exact low07
  · exact low08
  · exact low09
  · exact low10
  · exact low11
  · exact low12
  · exact low13
  · exact low14
  · exact low15
  · exact low16
  · exact low17

theorem low_row_checks (i : Nat) (hi : i < bridgeRouteCount) (hcross : (route i).cross = 8) :
    inspectRow i i = true := by
  have hi' : i < 172 := hi
  have hj : i/10 < 18 := by omega
  have hm : i ∈ List.range' (10*(i/10)) (if i/10=17 then 2 else 10) := by
    rw [List.mem_range']
    refine ⟨i%10,?_,by omega⟩
    split <;> omega
  have h := List.all_eq_true.mp (low_cert (i/10) hj) i hm
  simpa only [inspectLow,hcross,beq_self_eq_true,ite_true] using h

def actualLow (d : B) (i : Nat) : Perm5 := unknownAt d (route i).here

def projectedConstraint (d h : B) (i next : Nat) : Prop :=
  let row := route i
  let x := unknownAt d row.here
  let y := unknownAt d (route next).here
  let R := decode (code row.edge)
  R * termProd h (actualLow d) x y row.right * R⁻¹ *
      (termProd h (actualLow d) x y row.left)⁻¹ = knownAt h row.here

theorem original_forces_cycle_equations (j : ℤ) (d h : B)
    (orig : compareZ j d = target h) (i next : Nat) (hedge : (i,next) ∈ listedCycleEdges) :
    projectedConstraint d h i next :=
  row_raw_equation j d h orig i next (cycle_edge_checks i next hedge) (actualLow d) (fun _ _ _ => rfl)

theorem original_forces_low_equations (j : ℤ) (d h : B)
    (orig : compareZ j d = target h) (i : Nat) (hi : i < bridgeRouteCount)
    (hcross : (route i).cross = 8) : projectedConstraint d h i i :=
  row_raw_equation j d h orig i i (low_row_checks i hi hcross) (actualLow d) (fun _ _ _ => rfl)

#print axioms original_forces_cycle_equations
#print axioms original_forces_low_equations
end
end AK3.FactorBridge
