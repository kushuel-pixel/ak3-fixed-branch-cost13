import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1373, 1374, 1334, 1335, 1403, 1404, 1405, 1373, 1374, 1406, 1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1416, 1417, 1418, 1419, 1420, 1421]
private theorem checked : checkLowReceipt 71 receipt 1421 = true := by decide +kernel
theorem lowReceipt071 (rev : ReverseAll) : CheckedLow 71 :=
  checked_low rev 71 receipt 1421 checked
end AK3.FactorBridge
