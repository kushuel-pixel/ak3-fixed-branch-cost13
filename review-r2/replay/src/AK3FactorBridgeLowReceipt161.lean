import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [3107, 3108, 3109, 584, 585, 3110, 3111, 3112, 3113, 3114, 3115, 3116, 3117]
private theorem checked : checkLowReceipt 161 receipt 3117 = true := by decide +kernel
theorem lowReceipt161 (rev : ReverseAll) : CheckedLow 161 :=
  checked_low rev 161 receipt 3117 checked
end AK3.FactorBridge
