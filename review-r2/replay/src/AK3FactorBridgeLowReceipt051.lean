import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [648, 649, 698, 699, 700, 701, 1038, 648, 649, 698, 699, 700, 701, 1038, 1039, 1040, 1041, 1042, 1043]
private theorem checked : checkLowReceipt 51 receipt 1043 = true := by decide +kernel
theorem lowReceipt051 (rev : ReverseAll) : CheckedLow 51 :=
  checked_low rev 51 receipt 1043 checked
end AK3.FactorBridge
