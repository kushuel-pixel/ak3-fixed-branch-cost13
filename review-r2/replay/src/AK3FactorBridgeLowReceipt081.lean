import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1259, 1260, 1261, 1262, 1259, 1260, 1616, 1261, 1262, 1617, 1618, 1619, 1620]
private theorem checked : checkLowReceipt 81 receipt 1620 = true := by decide +kernel
theorem lowReceipt081 (rev : ReverseAll) : CheckedLow 81 :=
  checked_low rev 81 receipt 1620 checked
end AK3.FactorBridge
