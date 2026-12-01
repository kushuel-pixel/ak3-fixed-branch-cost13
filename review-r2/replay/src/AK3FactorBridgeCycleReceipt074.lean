import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 74 [1422, 1439, 1440, 1441, 1373, 1374, 1442, 1443, 1444, 1334, 1335, 1445, 1446, 1447, 1448, 1449, 1450, 1451, 1452, 1453, 1454, 1455, 1475, 1476, 1477, 1478, 1456, 1457, 1479, 1480, 1481, 1484, 1482, 1483, 1485, 1486, 1487, 1488, 1489, 1490, 1491] 1487 1491 = true := by decide +kernel
theorem cycleReceipt074 (rev : ReverseAll) : CheckedCycle 74 :=
  checked_cycle rev 74 [1422, 1439, 1440, 1441, 1373, 1374, 1442, 1443, 1444, 1334, 1335, 1445, 1446, 1447, 1448, 1449, 1450, 1451, 1452, 1453, 1454, 1455, 1475, 1476, 1477, 1478, 1456, 1457, 1479, 1480, 1481, 1484, 1482, 1483, 1485, 1486, 1487, 1488, 1489, 1490, 1491] 1487 1491 checked
end AK3.FactorBridge
