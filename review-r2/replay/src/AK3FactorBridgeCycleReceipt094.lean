import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 94 [1790, 1805, 1806, 1807, 1334, 1335, 1808, 1809, 1810, 1456, 1457, 1479, 1480, 1811, 1812, 1813, 1814, 1820, 1821, 1822, 1823, 154, 155, 1526, 1527, 1824, 1827, 1825, 1826, 1828, 1829, 1830, 1831, 1832, 1833, 1834] 1830 1834 = true := by decide +kernel
theorem cycleReceipt094 (rev : ReverseAll) : CheckedCycle 94 :=
  checked_cycle rev 94 [1790, 1805, 1806, 1807, 1334, 1335, 1808, 1809, 1810, 1456, 1457, 1479, 1480, 1811, 1812, 1813, 1814, 1820, 1821, 1822, 1823, 154, 155, 1526, 1527, 1824, 1827, 1825, 1826, 1828, 1829, 1830, 1831, 1832, 1833, 1834] 1830 1834 checked
end AK3.FactorBridge
