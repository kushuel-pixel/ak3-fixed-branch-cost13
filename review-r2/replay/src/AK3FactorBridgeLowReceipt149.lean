import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [2860, 2861, 2862, 2863, 2864, 2865, 2866, 2867, 2868, 2869, 2870, 2871, 2872]
private theorem checked : checkLowReceipt 149 receipt 2872 = true := by decide +kernel
theorem lowReceipt149 (rev : ReverseAll) : CheckedLow 149 :=
  checked_low rev 149 receipt 2872 checked
end AK3.FactorBridge
