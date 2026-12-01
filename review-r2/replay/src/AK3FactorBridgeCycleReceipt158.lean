import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 158 [2988, 3005, 3006, 3007, 617, 618, 3008, 3009, 3010, 779, 780, 3011, 3012, 3013, 3014, 3015, 3016, 3017, 3018, 3019, 3020, 3021, 3037, 3038, 3039, 3040, 610, 611, 3041, 3042, 3043, 3046, 3044, 3045, 3047, 3048, 3049, 3050, 3051, 3052, 3053] 3049 3053 = true := by decide +kernel
theorem cycleReceipt158 (rev : ReverseAll) : CheckedCycle 158 :=
  checked_cycle rev 158 [2988, 3005, 3006, 3007, 617, 618, 3008, 3009, 3010, 779, 780, 3011, 3012, 3013, 3014, 3015, 3016, 3017, 3018, 3019, 3020, 3021, 3037, 3038, 3039, 3040, 610, 611, 3041, 3042, 3043, 3046, 3044, 3045, 3047, 3048, 3049, 3050, 3051, 3052, 3053] 3049 3053 checked
end AK3.FactorBridge
