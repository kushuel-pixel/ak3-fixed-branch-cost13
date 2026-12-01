import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [121, 122, 123, 124, 121, 122, 1142, 123, 124, 1143, 1144, 1145, 1146]
private theorem checked : checkLowReceipt 57 receipt 1146 = true := by decide +kernel
theorem lowReceipt057 (rev : ReverseAll) : CheckedLow 57 :=
  checked_low rev 57 receipt 1146 checked
end AK3.FactorBridge
