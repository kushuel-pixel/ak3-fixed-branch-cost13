import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 58 [1115, 1132, 1133, 1134, 659, 660, 1135, 1136, 1137, 779, 780, 802, 803, 1138, 1139, 1140, 1141, 1147, 1148, 1149, 1150, 121, 122, 847, 848, 1151, 1154, 1152, 1153, 1155, 1156, 1157, 1158, 1159, 1160, 1161] 1157 1161 = true := by decide +kernel
theorem cycleReceipt058 (rev : ReverseAll) : CheckedCycle 58 :=
  checked_cycle rev 58 [1115, 1132, 1133, 1134, 659, 660, 1135, 1136, 1137, 779, 780, 802, 803, 1138, 1139, 1140, 1141, 1147, 1148, 1149, 1150, 121, 122, 847, 848, 1151, 1154, 1152, 1153, 1155, 1156, 1157, 1158, 1159, 1160, 1161] 1157 1161 checked
end AK3.FactorBridge
