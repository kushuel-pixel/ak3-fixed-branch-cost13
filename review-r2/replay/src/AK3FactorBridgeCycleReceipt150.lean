import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 150 [2826, 2843, 2844, 2845, 264, 265, 2846, 2847, 2848, 2810, 2811, 2849, 2850, 2851, 2852, 2853, 2854, 2855, 2856, 2857, 2858, 2859, 2873, 2874, 2875, 2876, 2879, 2877, 2878, 2880, 2881, 2882, 2883, 2884, 2885, 2886] 2882 2886 = true := by decide +kernel
theorem cycleReceipt150 (rev : ReverseAll) : CheckedCycle 150 :=
  checked_cycle rev 150 [2826, 2843, 2844, 2845, 264, 265, 2846, 2847, 2848, 2810, 2811, 2849, 2850, 2851, 2852, 2853, 2854, 2855, 2856, 2857, 2858, 2859, 2873, 2874, 2875, 2876, 2879, 2877, 2878, 2880, 2881, 2882, 2883, 2884, 2885, 2886] 2882 2886 checked
end AK3.FactorBridge
