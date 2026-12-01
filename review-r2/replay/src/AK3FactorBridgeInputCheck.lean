import AK3FactorBridgeInputShape
namespace AK3.FactorBridge
open AK3.FactorWitness

def splitChunk (j : Nat) : Bool := (List.range' (32*j) 32).all splitQ

theorem split_chunk_at (j i : Nat) (ok : splitChunk j = true)
    (lo : 32*j ≤ i) (hi : i < 32*j+32) : splitQ i = true := by
  apply List.all_eq_true.mp ok i
  exact List.mem_range'.mpr ⟨i - 32*j, by omega, by omega⟩

theorem split_outside (i : Nat) (hi : 1020 ≤ i) : splitQ i = true := by
  have hs : bridgeTuples.size = 17 := rfl
  have idx : 17 ≤ i/60 := by omega
  have he : bridgeTuples[i/60]? = none := by
    apply Array.getElem?_eq_none
    omega
  have hzero (j : Fin 8) : tuple i j = code 0 := by
    unfold tuple
    rw [he]
    rfl
  unfold splitQ
  rw [hzero 1]
  simp only [show (code 0).val = 0 from rfl,beq_self_eq_true,Bool.or_true,Bool.true_or]

end AK3.FactorBridge
