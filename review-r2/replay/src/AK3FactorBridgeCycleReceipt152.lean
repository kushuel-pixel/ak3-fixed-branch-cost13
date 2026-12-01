import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 152 [2852, 2853, 2855, 2856, 2857, 2858, 2887, 2873, 2874, 2875, 2888, 2852, 2853, 2855, 2856, 2857, 2858, 2887, 2890, 2906, 2907, 2908, 2909, 88, 89, 2910, 2911, 2912, 2913, 2914, 2915, 2852, 2853, 2855, 2856, 2857, 2858, 2887, 2889, 2916, 2917, 2918, 2824, 2919] 2916 2919 = true := by decide +kernel
theorem cycleReceipt152 (rev : ReverseAll) : CheckedCycle 152 :=
  checked_cycle rev 152 [2852, 2853, 2855, 2856, 2857, 2858, 2887, 2873, 2874, 2875, 2888, 2852, 2853, 2855, 2856, 2857, 2858, 2887, 2890, 2906, 2907, 2908, 2909, 88, 89, 2910, 2911, 2912, 2913, 2914, 2915, 2852, 2853, 2855, 2856, 2857, 2858, 2887, 2889, 2916, 2917, 2918, 2824, 2919] 2916 2919 checked
end AK3.FactorBridge
