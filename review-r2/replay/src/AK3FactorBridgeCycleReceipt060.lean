import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 60 [1139, 1140, 1147, 1148, 1149, 1162, 121, 122, 847, 848, 1163, 1139, 1140, 1165, 1179, 1180, 1181, 1182, 121, 122, 1183, 1184, 1185, 786, 787, 1186, 1187, 1188, 1189, 1190, 1191, 1139, 1140, 1164, 1192, 1193, 1194, 1113, 1195] 1192 1195 = true := by decide +kernel
theorem cycleReceipt060 (rev : ReverseAll) : CheckedCycle 60 :=
  checked_cycle rev 60 [1139, 1140, 1147, 1148, 1149, 1162, 121, 122, 847, 848, 1163, 1139, 1140, 1165, 1179, 1180, 1181, 1182, 121, 122, 1183, 1184, 1185, 786, 787, 1186, 1187, 1188, 1189, 1190, 1191, 1139, 1140, 1164, 1192, 1193, 1194, 1113, 1195] 1192 1195 checked
end AK3.FactorBridge
