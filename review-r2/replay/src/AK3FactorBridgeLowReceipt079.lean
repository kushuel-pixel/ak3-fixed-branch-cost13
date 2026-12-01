import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1463, 1464, 1257, 1258, 1570, 1571, 1572, 1463, 1464, 1573, 1574, 1575, 1576, 1577, 1578, 1285, 1286, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586]
private theorem checked : checkLowReceipt 79 receipt 1586 = true := by decide +kernel
theorem lowReceipt079 (rev : ReverseAll) : CheckedLow 79 :=
  checked_low rev 79 receipt 1586 checked
end AK3.FactorBridge
