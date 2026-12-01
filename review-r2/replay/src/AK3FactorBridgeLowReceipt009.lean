import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [228, 229, 230, 231, 232, 233, 234, 237, 235, 236, 238, 239, 240, 241]
private theorem checked : checkLowReceipt 9 receipt 241 = true := by decide +kernel
theorem lowReceipt009 (rev : ReverseAll) : CheckedLow 9 :=
  checked_low rev 9 receipt 241 checked
end AK3.FactorBridge
