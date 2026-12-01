import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 132 [2467, 2468, 2473, 2474, 2475, 2488, 659, 660, 661, 662, 2489, 2467, 2468, 2491, 2505, 2506, 2507, 2508, 659, 660, 2509, 2510, 2511, 2122, 2123, 2512, 2513, 2514, 2515, 2516, 2517, 2467, 2468, 2490, 2518, 2519, 2520, 2441, 2521] 2518 2521 = true := by decide +kernel
theorem cycleReceipt132 (rev : ReverseAll) : CheckedCycle 132 :=
  checked_cycle rev 132 [2467, 2468, 2473, 2474, 2475, 2488, 659, 660, 661, 662, 2489, 2467, 2468, 2491, 2505, 2506, 2507, 2508, 659, 660, 2509, 2510, 2511, 2122, 2123, 2512, 2513, 2514, 2515, 2516, 2517, 2467, 2468, 2490, 2518, 2519, 2520, 2441, 2521] 2518 2521 checked
end AK3.FactorBridge
