import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [194, 195, 228, 229, 230, 231, 426, 194, 195, 232, 233, 427, 428, 429, 430, 431, 432, 433, 434, 435]
private theorem checked : checkLowReceipt 19 receipt 435 = true := by decide +kernel
theorem lowReceipt019 (rev : ReverseAll) : CheckedLow 19 :=
  checked_low rev 19 receipt 435 checked
end AK3.FactorBridge
