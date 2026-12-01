import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [194, 195, 2117, 2118, 2119, 2120, 2121, 2122, 2123, 2124, 2125, 2126, 2129, 2127, 2128, 2130, 2131, 2132, 2133]
private theorem checked : checkLowReceipt 109 receipt 2133 = true := by decide +kernel
theorem lowReceipt109 (rev : ReverseAll) : CheckedLow 109 :=
  checked_low rev 109 receipt 2133 checked
end AK3.FactorBridge
