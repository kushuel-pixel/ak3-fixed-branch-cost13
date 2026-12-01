import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [154, 155, 1496, 1497, 154, 155, 1815, 1496, 1497, 1816, 1817, 1818, 1819]
private theorem checked : checkLowReceipt 93 receipt 1819 = true := by decide +kernel
theorem lowReceipt093 (rev : ReverseAll) : CheckedLow 93 :=
  checked_low rev 93 receipt 1819 checked
end AK3.FactorBridge
