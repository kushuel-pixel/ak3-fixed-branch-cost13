import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [659, 660, 1119, 1120, 659, 660, 2470, 1119, 1120, 2471, 2472]
private theorem checked : checkLowReceipt 129 receipt 2472 = true := by decide +kernel
theorem lowReceipt129 (rev : ReverseAll) : CheckedLow 129 :=
  checked_low rev 129 receipt 2472 checked
end AK3.FactorBridge
