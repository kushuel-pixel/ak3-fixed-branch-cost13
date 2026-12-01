import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [2122, 2123, 2191, 2192, 2193, 2194, 2195, 610, 611, 689, 690, 2196, 2199, 2197, 2198, 2200, 2201, 2202, 2203]
private theorem checked : checkLowReceipt 113 receipt 2203 = true := by decide +kernel
theorem lowReceipt113 (rev : ReverseAll) : CheckedLow 113 :=
  checked_low rev 113 receipt 2203 checked
end AK3.FactorBridge
