import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 96 [1812, 1813, 1820, 1821, 1822, 1835, 154, 155, 1526, 1527, 1836, 1812, 1813, 1838, 1852, 1853, 1854, 1855, 154, 155, 1856, 1857, 1858, 1463, 1464, 1859, 1860, 1861, 1862, 1863, 1864, 1812, 1813, 1837, 1865, 1866, 1867, 1788, 1868] 1865 1868 = true := by decide +kernel
theorem cycleReceipt096 (rev : ReverseAll) : CheckedCycle 96 :=
  checked_cycle rev 96 [1812, 1813, 1820, 1821, 1822, 1835, 154, 155, 1526, 1527, 1836, 1812, 1813, 1838, 1852, 1853, 1854, 1855, 154, 155, 1856, 1857, 1858, 1463, 1464, 1859, 1860, 1861, 1862, 1863, 1864, 1812, 1813, 1837, 1865, 1866, 1867, 1788, 1868] 1865 1868 checked
end AK3.FactorBridge
