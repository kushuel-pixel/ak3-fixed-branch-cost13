import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1456, 1457, 1458, 1459, 1460, 1461, 1462, 1463, 1464, 1465, 1466, 1467, 1470, 1468, 1469, 1471, 1472, 1473, 1474]
private theorem checked : checkLowReceipt 73 receipt 1474 = true := by decide +kernel
theorem lowReceipt073 (rev : ReverseAll) : CheckedLow 73 :=
  checked_low rev 73 receipt 1474 checked
end AK3.FactorBridge
