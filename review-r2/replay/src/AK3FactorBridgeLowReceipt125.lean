import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [2001, 2002, 2066, 2067, 2069, 2070, 2402, 314, 315, 2403, 2404, 2405, 2408, 2406, 2407, 2409, 2410, 2411, 2412]
private theorem checked : checkLowReceipt 125 receipt 2412 = true := by decide +kernel
theorem lowReceipt125 (rev : ReverseAll) : CheckedLow 125 :=
  checked_low rev 125 receipt 2412 checked
end AK3.FactorBridge
