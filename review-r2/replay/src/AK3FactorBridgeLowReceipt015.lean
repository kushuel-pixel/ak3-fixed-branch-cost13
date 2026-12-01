import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [314, 315, 192, 193, 350, 351, 352, 314, 315, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363]
private theorem checked : checkLowReceipt 15 receipt 363 = true := by decide +kernel
theorem lowReceipt015 (rev : ReverseAll) : CheckedLow 15 :=
  checked_low rev 15 receipt 363 checked
end AK3.FactorBridge
