import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 154 [2906, 2920, 2921, 2922, 88, 89, 2923, 2924, 2925, 2926, 2927, 2928, 2929, 2930, 2931, 2932, 2933, 2949, 2950, 2951, 2952, 617, 618, 2953, 2954, 2955, 2958, 2956, 2957, 2959, 2960, 2961, 2962, 2963, 2964, 2965] 2961 2965 = true := by decide +kernel
theorem cycleReceipt154 (rev : ReverseAll) : CheckedCycle 154 :=
  checked_cycle rev 154 [2906, 2920, 2921, 2922, 88, 89, 2923, 2924, 2925, 2926, 2927, 2928, 2929, 2930, 2931, 2932, 2933, 2949, 2950, 2951, 2952, 617, 618, 2953, 2954, 2955, 2958, 2956, 2957, 2959, 2960, 2961, 2962, 2963, 2964, 2965] 2961 2965 checked
end AK3.FactorBridge
