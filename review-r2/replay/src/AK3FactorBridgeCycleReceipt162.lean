import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 162 [3073, 3090, 3091, 3092, 610, 611, 3093, 3094, 3095, 659, 660, 3096, 3097, 3098, 3099, 3100, 3101, 3102, 3103, 3104, 3105, 3106, 3118, 3119, 3120, 3121, 3124, 3122, 3123, 3125, 3126, 3127, 3128, 3129, 3130, 3131] 3127 3131 = true := by decide +kernel
theorem cycleReceipt162 (rev : ReverseAll) : CheckedCycle 162 :=
  checked_cycle rev 162 [3073, 3090, 3091, 3092, 610, 611, 3093, 3094, 3095, 659, 660, 3096, 3097, 3098, 3099, 3100, 3101, 3102, 3103, 3104, 3105, 3106, 3118, 3119, 3120, 3121, 3124, 3122, 3123, 3125, 3126, 3127, 3128, 3129, 3130, 3131] 3127 3131 checked
end AK3.FactorBridge
