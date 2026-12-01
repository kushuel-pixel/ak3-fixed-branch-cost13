import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 82 [1587, 1604, 1605, 1606, 1463, 1464, 1607, 1608, 1609, 1257, 1258, 1610, 1611, 1612, 1613, 1614, 1615, 1621, 1622, 1623, 1624, 1259, 1260, 1275, 1276, 1625, 1628, 1626, 1627, 1629, 1630, 1631, 1632, 1633, 1634, 1635] 1631 1635 = true := by decide +kernel
theorem cycleReceipt082 (rev : ReverseAll) : CheckedCycle 82 :=
  checked_cycle rev 82 [1587, 1604, 1605, 1606, 1463, 1464, 1607, 1608, 1609, 1257, 1258, 1610, 1611, 1612, 1613, 1614, 1615, 1621, 1622, 1623, 1624, 1259, 1260, 1275, 1276, 1625, 1628, 1626, 1627, 1629, 1630, 1631, 1632, 1633, 1634, 1635] 1631 1635 checked
end AK3.FactorBridge
