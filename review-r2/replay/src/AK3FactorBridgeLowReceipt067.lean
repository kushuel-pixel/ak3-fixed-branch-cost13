import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1285, 1286, 1323, 1324, 1325, 1326, 1327, 1285, 1286, 1328, 1329, 1330, 1331, 1332, 1333, 1334, 1335, 1336, 1337, 1338, 1339, 1340, 1341, 1342, 1343]
private theorem checked : checkLowReceipt 67 receipt 1343 = true := by decide +kernel
theorem lowReceipt067 (rev : ReverseAll) : CheckedLow 67 :=
  checked_low rev 67 receipt 1343 checked
end AK3.FactorBridge
