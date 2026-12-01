import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1456, 1457, 154, 155, 1496, 1497, 1498, 1456, 1457, 154, 155, 1496, 1497, 1498, 1499, 1500, 1501, 1502, 1503]
private theorem checked : checkLowReceipt 75 receipt 1503 = true := by decide +kernel
theorem lowReceipt075 (rev : ReverseAll) : CheckedLow 75 :=
  checked_low rev 75 receipt 1503 checked
end AK3.FactorBridge
