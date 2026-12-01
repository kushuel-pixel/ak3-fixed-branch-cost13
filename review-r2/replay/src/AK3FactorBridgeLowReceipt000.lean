import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72]
private theorem checked : checkLowReceipt 0 receipt 72 = true := by decide +kernel
theorem lowReceipt000 (rev : ReverseAll) : CheckedLow 0 :=
  checked_low rev 0 receipt 72 checked
end AK3.FactorBridge
