import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 138 [2597, 2598, 2599, 2600, 2581, 2582, 2601, 2602, 2603, 228, 229, 2604, 2605, 2606, 2607, 2608, 2609, 2610, 2611, 2612, 2613, 2614, 2626, 2627, 2628, 2629, 2632, 2630, 2631, 2633, 2634, 2635, 2636, 2637, 2638, 2639] 2635 2639 = true := by decide +kernel
theorem cycleReceipt138 (rev : ReverseAll) : CheckedCycle 138 :=
  checked_cycle rev 138 [2597, 2598, 2599, 2600, 2581, 2582, 2601, 2602, 2603, 228, 229, 2604, 2605, 2606, 2607, 2608, 2609, 2610, 2611, 2612, 2613, 2614, 2626, 2627, 2628, 2629, 2632, 2630, 2631, 2633, 2634, 2635, 2636, 2637, 2638, 2639] 2635 2639 checked
end AK3.FactorBridge
