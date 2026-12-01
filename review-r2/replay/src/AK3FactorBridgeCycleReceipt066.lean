import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 66 [1269, 1270, 1271, 1257, 1258, 1272, 1273, 1274, 1259, 1260, 1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284, 1304, 1305, 1306, 1307, 1285, 1286, 1308, 1309, 1310, 1313, 1311, 1312, 1314, 1315, 1316, 1317, 1318, 1319, 1320] 1316 1320 = true := by decide +kernel
theorem cycleReceipt066 (rev : ReverseAll) : CheckedCycle 66 :=
  checked_cycle rev 66 [1269, 1270, 1271, 1257, 1258, 1272, 1273, 1274, 1259, 1260, 1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284, 1304, 1305, 1306, 1307, 1285, 1286, 1308, 1309, 1310, 1313, 1311, 1312, 1314, 1315, 1316, 1317, 1318, 1319, 1320] 1316 1320 checked
end AK3.FactorBridge
