import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [2001, 2002, 194, 195, 2117, 2118, 2430, 2001, 2002, 2119, 2120, 2431, 2432, 2433, 2434, 2122, 2123, 2435, 2436, 2437, 2438, 2439, 2440, 2441, 2442]
private theorem checked : checkLowReceipt 127 receipt 2442 = true := by decide +kernel
theorem lowReceipt127 (rev : ReverseAll) : CheckedLow 127 :=
  checked_low rev 127 receipt 2442 checked
end AK3.FactorBridge
