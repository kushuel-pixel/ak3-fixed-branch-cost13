import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [2581, 2582, 3267, 3268, 3269, 3270, 3271, 659, 660, 3272, 3273, 3274, 3277, 3275, 3276, 3278, 3279, 3280, 3281]
private theorem checked : checkLowReceipt 169 receipt 3281 = true := by decide +kernel
theorem lowReceipt169 (rev : ReverseAll) : CheckedLow 169 :=
  checked_low rev 169 receipt 3281 checked
end AK3.FactorBridge
