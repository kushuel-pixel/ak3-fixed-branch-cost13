import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 86 [1653, 1670, 1671, 1672, 1259, 1260, 1673, 1674, 1675, 1285, 1286, 1308, 1309, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1696, 1697, 1698, 1699, 1323, 1324, 1367, 1368, 1700, 1703, 1701, 1702, 1704, 1705, 1706, 1707, 1708, 1709, 1710] 1706 1710 = true := by decide +kernel
theorem cycleReceipt086 (rev : ReverseAll) : CheckedCycle 86 :=
  checked_cycle rev 86 [1653, 1670, 1671, 1672, 1259, 1260, 1673, 1674, 1675, 1285, 1286, 1308, 1309, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1696, 1697, 1698, 1699, 1323, 1324, 1367, 1368, 1700, 1703, 1701, 1702, 1704, 1705, 1706, 1707, 1708, 1709, 1710] 1706 1710 checked
end AK3.FactorBridge
