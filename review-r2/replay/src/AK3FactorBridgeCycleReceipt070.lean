import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 70 [1344, 1361, 1362, 1363, 1285, 1286, 1364, 1365, 1366, 1323, 1324, 1367, 1368, 1369, 1370, 1371, 1372, 1382, 1383, 1384, 1385, 1373, 1374, 1386, 1387, 1388, 1391, 1389, 1390, 1392, 1393, 1394, 1395, 1396, 1397, 1398] 1394 1398 = true := by decide +kernel
theorem cycleReceipt070 (rev : ReverseAll) : CheckedCycle 70 :=
  checked_cycle rev 70 [1344, 1361, 1362, 1363, 1285, 1286, 1364, 1365, 1366, 1323, 1324, 1367, 1368, 1369, 1370, 1371, 1372, 1382, 1383, 1384, 1385, 1373, 1374, 1386, 1387, 1388, 1391, 1389, 1390, 1392, 1393, 1394, 1395, 1396, 1397, 1398] 1394 1398 checked
end AK3.FactorBridge
