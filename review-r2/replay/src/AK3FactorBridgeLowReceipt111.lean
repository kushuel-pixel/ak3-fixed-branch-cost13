import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [194, 195, 659, 660, 1119, 1120, 2155, 194, 195, 659, 660, 1119, 1120, 2155, 2156, 2157, 2158, 2159, 2160]
private theorem checked : checkLowReceipt 111 receipt 2160 = true := by decide +kernel
theorem lowReceipt111 (rev : ReverseAll) : CheckedLow 111 :=
  checked_low rev 111 receipt 2160 checked
end AK3.FactorBridge
