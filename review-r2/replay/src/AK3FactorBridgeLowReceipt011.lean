import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [228, 229, 264, 265, 266, 267, 268, 228, 229, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279]
private theorem checked : checkLowReceipt 11 receipt 279 = true := by decide +kernel
theorem lowReceipt011 (rev : ReverseAll) : CheckedLow 11 :=
  checked_low rev 11 receipt 279 checked
end AK3.FactorBridge
