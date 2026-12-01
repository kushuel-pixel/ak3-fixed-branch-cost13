import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [2122, 2123, 1928, 1929, 2223, 2224, 2225, 2122, 2123, 2226, 2227, 2228, 2229, 2230, 2231, 779, 780, 2232, 2233, 2234, 2235, 2236, 2237, 2238, 2239]
private theorem checked : checkLowReceipt 115 receipt 2239 = true := by decide +kernel
theorem lowReceipt115 (rev : ReverseAll) : CheckedLow 115 :=
  checked_low rev 115 receipt 2239 checked
end AK3.FactorBridge
