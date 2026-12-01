import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1928, 1929, 2223, 2224, 2226, 2227, 2535, 779, 780, 2536, 2537, 2538, 2541, 2539, 2540, 2542, 2543, 2544, 2545]
private theorem checked : checkLowReceipt 133 receipt 2545 = true := by decide +kernel
theorem lowReceipt133 (rev : ReverseAll) : CheckedLow 133 :=
  checked_low rev 133 receipt 2545 checked
end AK3.FactorBridge
