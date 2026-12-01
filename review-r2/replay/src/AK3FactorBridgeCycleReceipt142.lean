import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 142 [2659, 2673, 2674, 2675, 1463, 1464, 2676, 2677, 2678, 2679, 2680, 2681, 2682, 2683, 2684, 2685, 2686, 2700, 2701, 2702, 2703, 2122, 2123, 2704, 2705, 2706, 2709, 2707, 2708, 2710, 2711, 2712, 2713, 2714, 2715, 2716] 2712 2716 = true := by decide +kernel
theorem cycleReceipt142 (rev : ReverseAll) : CheckedCycle 142 :=
  checked_cycle rev 142 [2659, 2673, 2674, 2675, 1463, 1464, 2676, 2677, 2678, 2679, 2680, 2681, 2682, 2683, 2684, 2685, 2686, 2700, 2701, 2702, 2703, 2122, 2123, 2704, 2705, 2706, 2709, 2707, 2708, 2710, 2711, 2712, 2713, 2714, 2715, 2716] 2712 2716 checked
end AK3.FactorBridge
