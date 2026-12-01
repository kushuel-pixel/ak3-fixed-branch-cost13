import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128]
private theorem checked : checkLowReceipt 3 receipt 128 = true := by decide +kernel
theorem lowReceipt003 (rev : ReverseAll) : CheckedLow 3 :=
  checked_low rev 3 receipt 128 checked
end AK3.FactorBridge
