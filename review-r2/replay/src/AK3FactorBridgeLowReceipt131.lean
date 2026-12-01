import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [659, 660, 2122, 2123, 2191, 2192, 2492, 659, 660, 2193, 2194, 2493, 2494, 2495, 2496, 610, 611, 2497, 2498, 2499, 2500, 2501, 2502, 2503, 2504]
private theorem checked : checkLowReceipt 131 receipt 2504 = true := by decide +kernel
theorem lowReceipt131 (rev : ReverseAll) : CheckedLow 131 :=
  checked_low rev 131 receipt 2504 checked
end AK3.FactorBridge
