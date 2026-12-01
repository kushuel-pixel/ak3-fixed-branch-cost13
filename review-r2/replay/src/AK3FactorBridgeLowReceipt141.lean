import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [2122, 2123, 2687, 2688, 2266, 2267, 2689, 1930, 1931, 2690, 2691, 2692, 2695, 2693, 2694, 2696, 2697, 2698, 2699]
private theorem checked : checkLowReceipt 141 receipt 2699 = true := by decide +kernel
theorem lowReceipt141 (rev : ReverseAll) : CheckedLow 141 :=
  checked_low rev 141 receipt 2699 checked
end AK3.FactorBridge
