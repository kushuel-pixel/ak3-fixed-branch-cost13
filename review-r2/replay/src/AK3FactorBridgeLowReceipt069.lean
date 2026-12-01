import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1373, 1374, 1375, 1376, 1373, 1374, 1377, 1375, 1376, 1378, 1379, 1380, 1381]
private theorem checked : checkLowReceipt 69 receipt 1381 = true := by decide +kernel
theorem lowReceipt069 (rev : ReverseAll) : CheckedLow 69 :=
  checked_low rev 69 receipt 1381 checked
end AK3.FactorBridge
