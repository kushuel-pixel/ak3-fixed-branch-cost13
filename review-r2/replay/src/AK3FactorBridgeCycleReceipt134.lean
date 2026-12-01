import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 134 [2505, 2522, 2523, 2524, 659, 660, 768, 769, 2525, 2122, 2123, 2208, 2209, 2526, 2527, 2528, 2529, 2530, 2531, 2532, 2533, 2534, 2546, 2547, 2548, 2549, 1928, 1929, 2263, 2264, 2550, 2553, 2551, 2552, 2554, 2555, 2556, 2557, 2558, 2559, 2560] 2556 2560 = true := by decide +kernel
theorem cycleReceipt134 (rev : ReverseAll) : CheckedCycle 134 :=
  checked_cycle rev 134 [2505, 2522, 2523, 2524, 659, 660, 768, 769, 2525, 2122, 2123, 2208, 2209, 2526, 2527, 2528, 2529, 2530, 2531, 2532, 2533, 2534, 2546, 2547, 2548, 2549, 1928, 1929, 2263, 2264, 2550, 2553, 2551, 2552, 2554, 2555, 2556, 2557, 2558, 2559, 2560] 2556 2560 checked
end AK3.FactorBridge
