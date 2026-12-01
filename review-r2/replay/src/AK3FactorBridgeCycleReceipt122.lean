import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 122 [2304, 2321, 2322, 2323, 1930, 1931, 2324, 2325, 2326, 779, 780, 1977, 1978, 2327, 2328, 2329, 2330, 2331, 2332, 2333, 2334, 2335, 2347, 2348, 2349, 2350, 192, 193, 2032, 2033, 2351, 2354, 2352, 2353, 2355, 2356, 2357, 2358, 2359, 2360, 2361] 2357 2361 = true := by decide +kernel
theorem cycleReceipt122 (rev : ReverseAll) : CheckedCycle 122 :=
  checked_cycle rev 122 [2304, 2321, 2322, 2323, 1930, 1931, 2324, 2325, 2326, 779, 780, 1977, 1978, 2327, 2328, 2329, 2330, 2331, 2332, 2333, 2334, 2335, 2347, 2348, 2349, 2350, 192, 193, 2032, 2033, 2351, 2354, 2352, 2353, 2355, 2356, 2357, 2358, 2359, 2360, 2361] 2357 2361 checked
end AK3.FactorBridge
