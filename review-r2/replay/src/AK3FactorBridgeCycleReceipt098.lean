import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 98 [1852, 1869, 1870, 1871, 154, 155, 1872, 1873, 1874, 1463, 1464, 1555, 1556, 1875, 1876, 1877, 1878, 1879, 1880, 1881, 1882, 1883, 1895, 1896, 1897, 1898, 1257, 1258, 1610, 1611, 1899, 1902, 1900, 1901, 1903, 1904, 1905, 1906, 1907, 1908, 1909] 1905 1909 = true := by decide +kernel
theorem cycleReceipt098 (rev : ReverseAll) : CheckedCycle 98 :=
  checked_cycle rev 98 [1852, 1869, 1870, 1871, 154, 155, 1872, 1873, 1874, 1463, 1464, 1555, 1556, 1875, 1876, 1877, 1878, 1879, 1880, 1881, 1882, 1883, 1895, 1896, 1897, 1898, 1257, 1258, 1610, 1611, 1899, 1902, 1900, 1901, 1903, 1904, 1905, 1906, 1907, 1908, 1909] 1905 1909 checked
end AK3.FactorBridge
