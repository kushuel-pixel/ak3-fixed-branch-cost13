import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [264, 265, 314, 315, 316, 317, 496, 264, 265, 318, 319, 497, 498, 499, 500, 501, 502, 503, 504, 505]
private theorem checked : checkLowReceipt 23 receipt 505 = true := by decide +kernel
theorem lowReceipt023 (rev : ReverseAll) : CheckedLow 23 :=
  checked_low rev 23 receipt 505 checked
end AK3.FactorBridge
