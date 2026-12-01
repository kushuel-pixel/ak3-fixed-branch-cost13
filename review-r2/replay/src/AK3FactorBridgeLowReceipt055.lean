import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [659, 660, 779, 780, 781, 782, 1102, 659, 660, 783, 784, 1103, 1104, 1105, 1106, 786, 787, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114]
private theorem checked : checkLowReceipt 55 receipt 1114 = true := by decide +kernel
theorem lowReceipt055 (rev : ReverseAll) : CheckedLow 55 :=
  checked_low rev 55 receipt 1114 checked
end AK3.FactorBridge
