import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [192, 193, 350, 351, 353, 354, 538, 541, 539, 540, 542, 543, 544, 545]
private theorem checked : checkLowReceipt 25 receipt 545 = true := by decide +kernel
theorem lowReceipt025 (rev : ReverseAll) : CheckedLow 25 :=
  checked_low rev 25 receipt 545 checked
end AK3.FactorBridge
