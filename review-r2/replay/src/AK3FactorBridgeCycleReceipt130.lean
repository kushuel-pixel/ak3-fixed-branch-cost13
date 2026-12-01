import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 130 [2443, 2460, 2461, 2462, 2001, 2002, 2463, 2464, 2465, 194, 195, 2138, 2139, 2466, 2467, 2468, 2469, 2473, 2474, 2475, 2476, 659, 660, 661, 662, 2477, 2480, 2478, 2479, 2481, 2482, 2483, 2484, 2485, 2486, 2487] 2483 2487 = true := by decide +kernel
theorem cycleReceipt130 (rev : ReverseAll) : CheckedCycle 130 :=
  checked_cycle rev 130 [2443, 2460, 2461, 2462, 2001, 2002, 2463, 2464, 2465, 194, 195, 2138, 2139, 2466, 2467, 2468, 2469, 2473, 2474, 2475, 2476, 659, 660, 661, 662, 2477, 2480, 2478, 2479, 2481, 2482, 2483, 2484, 2485, 2486, 2487] 2483 2487 checked
end AK3.FactorBridge
