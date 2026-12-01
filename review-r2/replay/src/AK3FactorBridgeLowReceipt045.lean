import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [584, 585, 586, 587, 584, 585, 939, 586, 587, 940, 941, 942, 943]
private theorem checked : checkLowReceipt 45 receipt 943 = true := by decide +kernel
theorem lowReceipt045 (rev : ReverseAll) : CheckedLow 45 :=
  checked_low rev 45 receipt 943 checked
end AK3.FactorBridge
