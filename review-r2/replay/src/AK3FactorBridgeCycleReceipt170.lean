import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 170 [3233, 3250, 3251, 3252, 582, 583, 3253, 3254, 3255, 698, 699, 3256, 3257, 3258, 3259, 3260, 3261, 3262, 3263, 3264, 3265, 3266, 3282, 3283, 3284, 3285, 2581, 2582, 3286, 3287, 3288, 3291, 3289, 3290, 3292, 3293, 3294, 3295, 3296, 3297, 3298] 3294 3298 = true := by decide +kernel
theorem cycleReceipt170 (rev : ReverseAll) : CheckedCycle 170 :=
  checked_cycle rev 170 [3233, 3250, 3251, 3252, 582, 583, 3253, 3254, 3255, 698, 699, 3256, 3257, 3258, 3259, 3260, 3261, 3262, 3263, 3264, 3265, 3266, 3282, 3283, 3284, 3285, 2581, 2582, 3286, 3287, 3288, 3291, 3289, 3290, 3292, 3293, 3294, 3295, 3296, 3297, 3298] 3294 3298 checked
end AK3.FactorBridge
