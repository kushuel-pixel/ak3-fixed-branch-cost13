import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 120 [2266, 2267, 2272, 2273, 2274, 2287, 1930, 1931, 1946, 1947, 2288, 2266, 2267, 2290, 2304, 2305, 2306, 2307, 1930, 1931, 2308, 2309, 2310, 779, 780, 2311, 2312, 2313, 2314, 2315, 2316, 2266, 2267, 2289, 2317, 2318, 2319, 2238, 2320] 2317 2320 = true := by decide +kernel
theorem cycleReceipt120 (rev : ReverseAll) : CheckedCycle 120 :=
  checked_cycle rev 120 [2266, 2267, 2272, 2273, 2274, 2287, 1930, 1931, 1946, 1947, 2288, 2266, 2267, 2290, 2304, 2305, 2306, 2307, 1930, 1931, 2308, 2309, 2310, 779, 780, 2311, 2312, 2313, 2314, 2315, 2316, 2266, 2267, 2289, 2317, 2318, 2319, 2238, 2320] 2317 2320 checked
end AK3.FactorBridge
