import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 166 [3151, 3165, 3166, 3167, 1259, 1260, 3168, 3169, 3170, 3171, 3172, 3173, 3174, 3175, 3176, 3177, 3178, 3194, 3195, 3196, 3197, 582, 583, 3198, 3199, 3200, 3203, 3201, 3202, 3204, 3205, 3206, 3207, 3208, 3209, 3210] 3206 3210 = true := by decide +kernel
theorem cycleReceipt166 (rev : ReverseAll) : CheckedCycle 166 :=
  checked_cycle rev 166 [3151, 3165, 3166, 3167, 1259, 1260, 3168, 3169, 3170, 3171, 3172, 3173, 3174, 3175, 3176, 3177, 3178, 3194, 3195, 3196, 3197, 582, 583, 3198, 3199, 3200, 3203, 3201, 3202, 3204, 3205, 3206, 3207, 3208, 3209, 3210] 3206 3210 checked
end AK3.FactorBridge
