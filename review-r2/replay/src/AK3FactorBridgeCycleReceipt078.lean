import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 78 [1504, 1521, 1522, 1456, 1457, 1523, 1524, 1525, 154, 155, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1551, 1552, 1553, 1554, 1463, 1464, 1555, 1556, 1557, 1560, 1558, 1559, 1561, 1562, 1563, 1564, 1565, 1566, 1567] 1563 1567 = true := by decide +kernel
theorem cycleReceipt078 (rev : ReverseAll) : CheckedCycle 78 :=
  checked_cycle rev 78 [1504, 1521, 1522, 1456, 1457, 1523, 1524, 1525, 154, 155, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1551, 1552, 1553, 1554, 1463, 1464, 1555, 1556, 1557, 1560, 1558, 1559, 1561, 1562, 1563, 1564, 1565, 1566, 1567] 1563 1567 checked
end AK3.FactorBridge
