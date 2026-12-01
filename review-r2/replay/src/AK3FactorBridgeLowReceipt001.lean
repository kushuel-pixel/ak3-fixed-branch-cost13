import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97]
private theorem checked : checkLowReceipt 1 receipt 97 = true := by decide +kernel
theorem lowReceipt001 (rev : ReverseAll) : CheckedLow 1 :=
  checked_low rev 1 receipt 97 checked
end AK3.FactorBridge
