import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [2615, 2616, 2617, 65, 66, 2618, 2619, 2620, 2621, 2622, 2623, 2624, 2625]
private theorem checked : checkLowReceipt 137 receipt 2625 = true := by decide +kernel
theorem lowReceipt137 (rev : ReverseAll) : CheckedLow 137 :=
  checked_low rev 137 receipt 2625 checked
end AK3.FactorBridge
