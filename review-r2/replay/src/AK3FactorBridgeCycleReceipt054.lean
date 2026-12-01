import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 54 [1044, 1061, 1062, 648, 649, 1063, 1064, 1065, 698, 699, 711, 712, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1085, 1086, 1087, 1088, 659, 660, 768, 769, 1089, 1092, 1090, 1091, 1093, 1094, 1095, 1096, 1097, 1098, 1099] 1095 1099 = true := by decide +kernel
theorem cycleReceipt054 (rev : ReverseAll) : CheckedCycle 54 :=
  checked_cycle rev 54 [1044, 1061, 1062, 648, 649, 1063, 1064, 1065, 698, 699, 711, 712, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1085, 1086, 1087, 1088, 659, 660, 768, 769, 1089, 1092, 1090, 1091, 1093, 1094, 1095, 1096, 1097, 1098, 1099] 1095 1099 checked
end AK3.FactorBridge
