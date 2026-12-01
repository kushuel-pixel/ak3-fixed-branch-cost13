import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [582, 583, 3179, 3180, 3181, 3182, 3183, 1930, 1931, 3184, 3185, 3186, 3189, 3187, 3188, 3190, 3191, 3192, 3193]
private theorem checked : checkLowReceipt 165 receipt 3193 = true := by decide +kernel
theorem lowReceipt165 (rev : ReverseAll) : CheckedLow 165 :=
  checked_low rev 165 receipt 3193 checked
end AK3.FactorBridge
