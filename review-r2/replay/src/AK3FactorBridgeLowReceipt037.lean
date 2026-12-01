import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 793, 791, 792, 794, 795, 796, 797]
private theorem checked : checkLowReceipt 37 receipt 797 = true := by decide +kernel
theorem lowReceipt037 (rev : ReverseAll) : CheckedLow 37 :=
  checked_low rev 37 receipt 797 checked
end AK3.FactorBridge
