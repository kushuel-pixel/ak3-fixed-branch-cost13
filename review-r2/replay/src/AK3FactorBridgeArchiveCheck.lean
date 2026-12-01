import AK3FactorBridgeArchiveFlat
import AK3FactorBridgeArchiveReceipt

namespace AK3.FactorBridge
set_option maxRecDepth 28000
set_option maxHeartbeats 10000000

def flatTest (k i : Nat) : Bool :=
  gateTest (oldCode k).1 (flatArchive k) i

def flatGateSlice (k j : Nat) : Bool :=
  (List.range' (70*j) 70).all (flatTest k)


theorem flat_slice_sound {k j i : Nat} (h : flatGateSlice k j = true)
    (lo : 70*j ≤ i) (hi : i < 70*j+70) : flatTest k i = true := by
  apply List.all_eq_true.mp h i
  exact List.mem_range'.mpr ⟨i - 70*j, by omega, by omega⟩
end AK3.FactorBridge
