import AK3FactorBridgeNodeSemantics
namespace AK3.FactorBridge

def rankOK (i : Nat) : Prop :=
  let x := nodeArgs (signature i)
  if x.tag = 0 then x.a < i ∧ x.b < i
  else if x.tag = 1 then x.a < i else True

instance (i : Nat) : Decidable (rankOK i) := by unfold rankOK; infer_instance

def rankSlice (j : Nat) : Bool :=
  (List.range' (60+240*j) 240).all fun i => if i < nodeBound then decide (rankOK i) else true

theorem rank_slice_sound {i j : Nat} (pass : rankSlice j = true)
    (lo : 60+240*j ≤ i) (hi : i < 60+240*j+240) (valid : i < nodeBound) :
    rankOK i := by
  have h : i ∈ List.range' (60+240*j) 240 := List.mem_range'.mpr ⟨i - (60+240*j), by omega, by omega⟩
  have check := List.all_eq_true.mp pass i h
  simp only [valid,ite_true,decide_eq_true_eq] at check
  exact check

end AK3.FactorBridge
