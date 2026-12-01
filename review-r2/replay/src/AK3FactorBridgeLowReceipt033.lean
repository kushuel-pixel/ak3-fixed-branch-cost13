import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [698, 699, 700, 701, 698, 699, 702, 700, 701, 703, 704, 705, 706]
private theorem checked : checkLowReceipt 33 receipt 706 = true := by decide +kernel
theorem lowReceipt033 (rev : ReverseAll) : CheckedLow 33 :=
  checked_low rev 33 receipt 706 checked
end AK3.FactorBridge
