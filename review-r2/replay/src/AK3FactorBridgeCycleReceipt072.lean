import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 72 [1370, 1371, 1382, 1383, 1384, 1399, 1373, 1374, 1386, 1387, 1400, 1370, 1371, 1402, 1422, 1423, 1424, 1425, 1373, 1374, 1426, 1427, 1428, 1334, 1335, 1429, 1430, 1431, 1432, 1433, 1434, 1370, 1371, 1401, 1435, 1436, 1437, 1342, 1438] 1435 1438 = true := by decide +kernel
theorem cycleReceipt072 (rev : ReverseAll) : CheckedCycle 72 :=
  checked_cycle rev 72 [1370, 1371, 1382, 1383, 1384, 1399, 1373, 1374, 1386, 1387, 1400, 1370, 1371, 1402, 1422, 1423, 1424, 1425, 1373, 1374, 1426, 1427, 1428, 1334, 1335, 1429, 1430, 1431, 1432, 1433, 1434, 1370, 1371, 1401, 1435, 1436, 1437, 1342, 1438] 1435 1438 checked
end AK3.FactorBridge
