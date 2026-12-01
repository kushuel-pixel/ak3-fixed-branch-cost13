import AK3FactorBridgeLow00
import AK3FactorBridgeLow01
import AK3FactorBridgeLow02
import AK3FactorBridgeLow03
import AK3FactorBridgeLow04
import AK3FactorBridgeLow05
import AK3FactorBridgeLow06
import AK3FactorBridgeLow07
import AK3FactorBridgeLow08
import AK3FactorBridgeLow09
import AK3FactorBridgeLow10
import AK3FactorBridgeLow11
import AK3FactorBridgeLow12
import AK3FactorBridgeLow13
import AK3FactorBridgeLow14
import AK3FactorBridgeLow15
import AK3FactorBridgeLow16
import AK3FactorBridgeLow17
import AK3FactorBridgeCycle0
import AK3FactorBridgeCycle1
import AK3FactorBridgeCyclePart2_0
import AK3FactorBridgeCyclePart2_1
import AK3FactorBridgeCyclePart2_2
import AK3FactorBridgeCyclePart2_3
import AK3FactorBridgeCyclePart2_4
import AK3FactorBridgeCyclePart2_5
import AK3FactorBridgeCyclePart3_0
import AK3FactorBridgeCyclePart3_1
import AK3FactorBridgeCyclePart3_2
import AK3FactorBridgeCyclePart3_3
import AK3FactorBridgeCyclePart3_4
import AK3FactorBridgeCyclePart3_5
import AK3FactorBridgeCyclePart4_0
import AK3FactorBridgeCyclePart4_1
import AK3FactorBridgeCyclePart4_2
import AK3FactorBridgeCyclePart4_3
import AK3FactorBridgeCyclePart4_4
import AK3FactorBridgeCyclePart4_5
import AK3FactorBridgeCyclePart5_0
import AK3FactorBridgeCyclePart5_1
import AK3FactorBridgeCyclePart5_2
import AK3FactorBridgeCyclePart5_3
import AK3FactorBridgeCyclePart5_4
import AK3FactorBridgeCyclePart5_5
namespace AK3.FactorBridge
set_option maxRecDepth 35000
set_option maxHeartbeats 6000000
theorem allCycleChecks (k : Nat) (hk : k < 6) : inspectCycle k = true := by
  interval_cases k
  · exact cycle0
  · exact cycle1
  · apply cycleSlices 2 (by decide +kernel)
    intro j hj
    interval_cases j
    · exact cycle2_0
    · exact cycle2_1
    · exact cycle2_2
    · exact cycle2_3
    · exact cycle2_4
    · exact cycle2_5
  · apply cycleSlices 3 (by decide +kernel)
    intro j hj
    interval_cases j
    · exact cycle3_0
    · exact cycle3_1
    · exact cycle3_2
    · exact cycle3_3
    · exact cycle3_4
    · exact cycle3_5
  · apply cycleSlices 4 (by decide +kernel)
    intro j hj
    interval_cases j
    · exact cycle4_0
    · exact cycle4_1
    · exact cycle4_2
    · exact cycle4_3
    · exact cycle4_4
    · exact cycle4_5
  · apply cycleSlices 5 (by decide +kernel)
    intro j hj
    interval_cases j
    · exact cycle5_0
    · exact cycle5_1
    · exact cycle5_2
    · exact cycle5_3
    · exact cycle5_4
    · exact cycle5_5

theorem cycle_edge_checks (i next : Nat) (h : (i,next) ∈ listedCycleEdges) :
    inspectRow i next = true := by
  obtain ⟨rows,hr,he⟩ := List.mem_flatMap.mp h
  obtain ⟨k,hk,hs⟩ := List.mem_iff_getElem.mp hr
  have hn : k < 6 := hk
  have hget : cycleRows[k]?.getD [] = rows := by simp [hk,hs]
  have hh := allCycleChecks k hn
  unfold inspectCycle at hh
  rw [hget] at hh
  exact List.all_eq_true.mp hh (i,next) he

#print axioms cycle_edge_checks
end AK3.FactorBridge

