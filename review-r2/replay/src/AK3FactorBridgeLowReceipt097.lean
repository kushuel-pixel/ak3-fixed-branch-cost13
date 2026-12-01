import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1257, 1258, 1570, 1571, 1573, 1574, 1884, 1285, 1286, 1885, 1886, 1887, 1890, 1888, 1889, 1891, 1892, 1893, 1894]
private theorem checked : checkLowReceipt 97 receipt 1894 = true := by decide +kernel
theorem lowReceipt097 (rev : ReverseAll) : CheckedLow 97 :=
  checked_low rev 97 receipt 1894 checked
end AK3.FactorBridge
