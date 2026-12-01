import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [2581, 2582, 228, 229, 2583, 2584, 2585, 2581, 2582, 2586, 2587, 2588, 2589, 2590, 2591, 2592, 2593, 2594, 2595, 2596]
private theorem checked : checkLowReceipt 136 receipt 2596 = true := by decide +kernel
theorem lowReceipt136 (rev : ReverseAll) : CheckedLow 136 :=
  checked_low rev 136 receipt 2596 checked
end AK3.FactorBridge
