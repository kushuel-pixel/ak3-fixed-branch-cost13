import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 62 [1179, 1196, 1197, 1198, 121, 122, 1199, 1200, 1201, 786, 787, 878, 879, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209, 1210, 1222, 1223, 1224, 1225, 582, 583, 933, 934, 1226, 1229, 1227, 1228, 1230, 1231, 1232, 1233, 1234, 1235, 1236] 1232 1236 = true := by decide +kernel
theorem cycleReceipt062 (rev : ReverseAll) : CheckedCycle 62 :=
  checked_cycle rev 62 [1179, 1196, 1197, 1198, 121, 122, 1199, 1200, 1201, 786, 787, 878, 879, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209, 1210, 1222, 1223, 1224, 1225, 582, 583, 933, 934, 1226, 1229, 1227, 1228, 1230, 1231, 1232, 1233, 1234, 1235, 1236] 1232 1236 checked
end AK3.FactorBridge
