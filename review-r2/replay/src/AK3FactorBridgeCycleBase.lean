import AK3FactorBridgeRouteCheck
namespace AK3.FactorBridge

def edgeAt (k i : Nat) : Bool :=
  match (pairList (cycleRows[k]?.getD []))[i]? with
  | none => true
  | some (r,n) => inspectRow r n

def edgeSlice (k j : Nat) : Bool := (List.range' (3*j) 3).all (edgeAt k)

theorem cycleSlices (k : Nat) (len : (pairList (cycleRows[k]?.getD [])).length ≤ 18)
    (h : ∀ j < 6, edgeSlice k j = true) : inspectCycle k = true := by
  apply List.all_eq_true.mpr
  intro row hr
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hr
  have hj : i/3 < 6 := by omega
  have hm : i ∈ List.range' (3*(i/3)) 3 := by rw [List.mem_range']; exact ⟨i%3,by omega,by omega⟩
  have hh := List.all_eq_true.mp (h (i/3) hj) i hm
  have e : (pairList (cycleRows[k]?.getD []))[i]? = some row := by simp [hi,he]
  simpa only [edgeAt,e] using hh
end AK3.FactorBridge
