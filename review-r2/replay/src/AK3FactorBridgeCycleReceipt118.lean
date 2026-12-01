import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 118 [2240, 2257, 2258, 2259, 2122, 2123, 2260, 2261, 2262, 1928, 1929, 2263, 2264, 2265, 2266, 2267, 2268, 2272, 2273, 2274, 2275, 1930, 1931, 1946, 1947, 2276, 2279, 2277, 2278, 2280, 2281, 2282, 2283, 2284, 2285, 2286] 2282 2286 = true := by decide +kernel
theorem cycleReceipt118 (rev : ReverseAll) : CheckedCycle 118 :=
  checked_cycle rev 118 [2240, 2257, 2258, 2259, 2122, 2123, 2260, 2261, 2262, 1928, 1929, 2263, 2264, 2265, 2266, 2267, 2268, 2272, 2273, 2274, 2275, 1930, 1931, 1946, 1947, 2276, 2279, 2277, 2278, 2280, 2281, 2282, 2283, 2284, 2285, 2286] 2282 2286 checked
end AK3.FactorBridge
