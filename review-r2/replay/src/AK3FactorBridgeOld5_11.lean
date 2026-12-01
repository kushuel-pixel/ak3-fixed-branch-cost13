import AK3FactorBridgeArchiveCheck

namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
private theorem first_half : (List.range' 770 35).all (flatTest 5) = true := by decide +kernel
private theorem second_half : (List.range' 805 35).all (flatTest 5) = true := by decide +kernel

theorem old_ok_5_11 : flatGateSlice 5 11 = true := by
  have hsplit : List.range' (70*11) 70 = List.range' 770 35 ++ List.range' 805 35 := by decide
  unfold flatGateSlice
  rw [hsplit,List.all_append,first_half,second_half]
  rfl
end AK3.FactorBridge
