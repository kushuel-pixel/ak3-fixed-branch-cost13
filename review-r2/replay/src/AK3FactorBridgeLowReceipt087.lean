import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1323, 1324, 1373, 1374, 1375, 1376, 1715, 1323, 1324, 1373, 1374, 1375, 1376, 1715, 1716, 1717, 1718, 1719, 1720]
private theorem checked : checkLowReceipt 87 receipt 1720 = true := by decide +kernel
theorem lowReceipt087 (rev : ReverseAll) : CheckedLow 87 :=
  checked_low rev 87 receipt 1720 checked
end AK3.FactorBridge
