import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1930, 1931, 779, 780, 1956, 1957, 2291, 1930, 1931, 1958, 1959, 2292, 2293, 2294, 2295, 1961, 1962, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303]
private theorem checked : checkLowReceipt 119 receipt 2303 = true := by decide +kernel
theorem lowReceipt119 (rev : ReverseAll) : CheckedLow 119 :=
  checked_low rev 119 receipt 2303 checked
end AK3.FactorBridge
