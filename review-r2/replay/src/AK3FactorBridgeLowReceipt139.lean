import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1463, 1464, 2644, 2645, 2646, 2647, 2648, 2649, 2650, 1412, 1413, 2651, 2652, 2653, 2654, 2655, 2656, 2657, 2658]
private theorem checked : checkLowReceipt 139 receipt 2658 = true := by decide +kernel
theorem lowReceipt139 (rev : ReverseAll) : CheckedLow 139 :=
  checked_low rev 139 receipt 2658 checked
end AK3.FactorBridge
