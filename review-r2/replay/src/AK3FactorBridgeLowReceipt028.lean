import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [582, 583, 584, 585, 586, 587, 588, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593]
private theorem checked : checkLowReceipt 28 receipt 593 = true := by decide +kernel
theorem lowReceipt028 (rev : ReverseAll) : CheckedLow 28 :=
  checked_low rev 28 receipt 593 checked
end AK3.FactorBridge
