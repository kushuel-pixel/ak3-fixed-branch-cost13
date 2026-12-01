import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [659, 660, 728, 729, 731, 732, 1074, 65, 66, 1075, 1076, 1077, 1080, 1078, 1079, 1081, 1082, 1083, 1084]
private theorem checked : checkLowReceipt 53 receipt 1084 = true := by decide +kernel
theorem lowReceipt053 (rev : ReverseAll) : CheckedLow 53 :=
  checked_low rev 53 receipt 1084 checked
end AK3.FactorBridge
