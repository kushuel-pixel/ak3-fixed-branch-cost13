import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [264, 265, 2810, 2811, 2812, 2813, 2814, 264, 265, 2815, 2816, 2817, 2818, 2819, 2820, 2821, 2822, 2823, 2824, 2825]
private theorem checked : checkLowReceipt 147 receipt 2825 = true := by decide +kernel
theorem lowReceipt147 (rev : ReverseAll) : CheckedLow 147 :=
  checked_low rev 147 receipt 2825 checked
end AK3.FactorBridge
