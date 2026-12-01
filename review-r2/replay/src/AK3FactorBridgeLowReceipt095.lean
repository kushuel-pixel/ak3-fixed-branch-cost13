import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [154, 155, 1463, 1464, 1536, 1537, 1839, 154, 155, 1538, 1539, 1840, 1841, 1842, 1843, 88, 89, 1844, 1845, 1846, 1847, 1848, 1849, 1850, 1851]
private theorem checked : checkLowReceipt 95 receipt 1851 = true := by decide +kernel
theorem lowReceipt095 (rev : ReverseAll) : CheckedLow 95 :=
  checked_low rev 95 receipt 1851 checked
end AK3.FactorBridge
