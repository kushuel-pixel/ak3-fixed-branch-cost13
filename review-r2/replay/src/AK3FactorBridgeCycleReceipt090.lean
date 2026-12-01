import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 90 [1721, 1736, 1737, 1323, 1324, 1738, 1739, 1740, 1373, 1374, 1386, 1387, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1760, 1761, 1762, 1763, 1334, 1335, 1445, 1446, 1764, 1767, 1765, 1766, 1768, 1769, 1770, 1771, 1772, 1773, 1774] 1770 1774 = true := by decide +kernel
theorem cycleReceipt090 (rev : ReverseAll) : CheckedCycle 90 :=
  checked_cycle rev 90 [1721, 1736, 1737, 1323, 1324, 1738, 1739, 1740, 1373, 1374, 1386, 1387, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1760, 1761, 1762, 1763, 1334, 1335, 1445, 1446, 1764, 1767, 1765, 1766, 1768, 1769, 1770, 1771, 1772, 1773, 1774] 1770 1774 checked
end AK3.FactorBridge
