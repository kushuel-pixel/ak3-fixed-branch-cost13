import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163]
private theorem checked : checkLowReceipt 5 receipt 163 = true := by decide +kernel
theorem lowReceipt005 (rev : ReverseAll) : CheckedLow 5 :=
  checked_low rev 5 receipt 163 checked
end AK3.FactorBridge
