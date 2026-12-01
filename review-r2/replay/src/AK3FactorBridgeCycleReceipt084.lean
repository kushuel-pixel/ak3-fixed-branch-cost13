import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 84 [1613, 1614, 1621, 1622, 1623, 1636, 1259, 1260, 1275, 1276, 1637, 1613, 1614, 1639, 1653, 1654, 1655, 1656, 1259, 1260, 1657, 1658, 1659, 1285, 1286, 1660, 1661, 1662, 1663, 1664, 1665, 1613, 1614, 1638, 1666, 1667, 1668, 1585, 1669] 1666 1669 = true := by decide +kernel
theorem cycleReceipt084 (rev : ReverseAll) : CheckedCycle 84 :=
  checked_cycle rev 84 [1613, 1614, 1621, 1622, 1623, 1636, 1259, 1260, 1275, 1276, 1637, 1613, 1614, 1639, 1653, 1654, 1655, 1656, 1259, 1260, 1657, 1658, 1659, 1285, 1286, 1660, 1661, 1662, 1663, 1664, 1665, 1613, 1614, 1638, 1666, 1667, 1668, 1585, 1669] 1666 1669 checked
end AK3.FactorBridge
