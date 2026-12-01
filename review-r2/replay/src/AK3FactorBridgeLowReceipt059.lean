import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [121, 122, 786, 787, 857, 858, 1166, 121, 122, 859, 860, 1167, 1168, 1169, 1170, 862, 863, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178]
private theorem checked : checkLowReceipt 59 receipt 1178 = true := by decide +kernel
theorem lowReceipt059 (rev : ReverseAll) : CheckedLow 59 :=
  checked_low rev 59 receipt 1178 checked
end AK3.FactorBridge
