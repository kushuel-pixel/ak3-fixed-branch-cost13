import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [264, 265, 2773, 2774, 2775, 2776, 2777, 228, 229, 2778, 2779, 2780, 2783, 2781, 2782, 2784, 2785, 2786, 2787]
private theorem checked : checkLowReceipt 145 receipt 2787 = true := by decide +kernel
theorem lowReceipt145 (rev : ReverseAll) : CheckedLow 145 :=
  checked_low rev 145 receipt 2787 checked
end AK3.FactorBridge
