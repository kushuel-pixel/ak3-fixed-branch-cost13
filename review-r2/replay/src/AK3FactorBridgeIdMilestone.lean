import AK3FactorBridgeLowIdsPart00
import AK3FactorBridgeLowIdsPart01
import AK3FactorBridgeLowIdsPart02
import AK3FactorBridgeLowIdsPart03
import AK3FactorBridgeLowIdsPart04
import AK3FactorBridgeLowIdsPart05
import AK3FactorBridgeLowIdsPart06
import AK3FactorBridgeLowIdsPart07
import AK3FactorBridgeLowIdsPart08
import AK3FactorBridgeLowIdsPart09
import AK3FactorBridgeLowIdsPart10
import AK3FactorBridgeLowIdsPart11
import AK3FactorBridgeLowIdsPart12
import AK3FactorBridgeLowIdsPart13
import AK3FactorBridgeLowIdsPart14
import AK3FactorBridgeLowIdsPart15
import AK3FactorBridgeLowIdsPart16
import AK3FactorBridgeLowIdsPart17
import AK3FactorBridgeLowIdsPart18
import AK3FactorBridgeLowIdsPart19
import AK3FactorBridgeLowIdsPart20
import AK3FactorBridgeLowIdsPart21
import AK3FactorBridgeLowIdsPart22
import AK3FactorBridgeLowIdsPart23
import AK3FactorBridgeLowIdsPart24
import AK3FactorBridgeLowIdsPart25
import AK3FactorBridgeLowIdsPart26
import AK3FactorBridgeLowIdsPart27
import AK3FactorBridgeLowIdsPart28
import AK3FactorBridgeRootIdsPart0_0
import AK3FactorBridgeRootIdsPart0_1
import AK3FactorBridgeRootIdsPart1_0
import AK3FactorBridgeRootIdsPart1_1
import AK3FactorBridgeRootIdsPart1_2
import AK3FactorBridgeRootIdsPart1_3

namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

theorem all_low_id_slices (j : Nat) (hj : j < 29) : lowIdSlice j = true := by
  interval_cases j
  · exact lowIdsPart00
  · exact lowIdsPart01
  · exact lowIdsPart02
  · exact lowIdsPart03
  · exact lowIdsPart04
  · exact lowIdsPart05
  · exact lowIdsPart06
  · exact lowIdsPart07
  · exact lowIdsPart08
  · exact lowIdsPart09
  · exact lowIdsPart10
  · exact lowIdsPart11
  · exact lowIdsPart12
  · exact lowIdsPart13
  · exact lowIdsPart14
  · exact lowIdsPart15
  · exact lowIdsPart16
  · exact lowIdsPart17
  · exact lowIdsPart18
  · exact lowIdsPart19
  · exact lowIdsPart20
  · exact lowIdsPart21
  · exact lowIdsPart22
  · exact lowIdsPart23
  · exact lowIdsPart24
  · exact lowIdsPart25
  · exact lowIdsPart26
  · exact lowIdsPart27
  · exact lowIdsPart28

theorem all_low_registers (i : Nat) (hi : i < bridgeRouteCount) : lowIdCheck i = true := by
  have hi' : i < 172 := hi
  have hj : i/6 < 29 := by omega
  have hm : i ∈ List.range' (6*(i/6)) 6 := by rw [List.mem_range']; exact ⟨i%6,by omega,by omega⟩
  have h := List.all_eq_true.mp (all_low_id_slices (i/6) hj) i hm
  simpa only [hi,ite_true] using h

private theorem complete_slices {α : Type} (a b : List α) (n : Nat)
    (ha : a.length ≤ 3*n) (hb : b.length ≤ 3*n)
    (h : ∀ j < n, (a.drop (3*j)).take 3 = (b.drop (3*j)).take 3) :
    a = b := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < 3*n
  · have hq : k/3 < n := by omega
    have hr : k%3 < 3 := Nat.mod_lt _ (by decide)
    have eq := congrArg (fun l : List α => l[k%3]?) (h (k/3) hq)
    simp only [List.getElem?_take,hr,ite_true,List.getElem?_drop] at eq
    have hs : 3*(k/3)+k%3 = k := by omega
    simpa only [hs] using eq
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem first_plan_id_match : newRoots 0 = archivedRoots 0 := by
  apply complete_slices _ _ 2 (by decide +kernel) (by decide +kernel)
  intro j hj
  interval_cases j
  · exact rootIdSlice_eq _ _ rootIdsPart0_0
  · exact rootIdSlice_eq _ _ rootIdsPart0_1

theorem second_plan_id_match : newRoots 1 = archivedRoots 1 := by
  apply complete_slices _ _ 4 (by decide +kernel) (by decide +kernel)
  intro j hj
  interval_cases j
  · exact rootIdSlice_eq _ _ rootIdsPart1_0
  · exact rootIdSlice_eq _ _ rootIdsPart1_1
  · exact rootIdSlice_eq _ _ rootIdsPart1_2
  · exact rootIdSlice_eq _ _ rootIdsPart1_3

#print axioms all_low_registers
#print axioms first_plan_id_match
#print axioms second_plan_id_match
end AK3.FactorBridge
