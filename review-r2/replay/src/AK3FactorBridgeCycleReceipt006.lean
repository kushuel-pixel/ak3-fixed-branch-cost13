import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 6 [129, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 164, 165, 166, 167, 170, 168, 169, 171, 172, 173, 174, 175, 176, 177] 173 177 = true := by decide +kernel
theorem cycleReceipt006 (rev : ReverseAll) : CheckedCycle 6 :=
  checked_cycle rev 6 [129, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 164, 165, 166, 167, 170, 168, 169, 171, 172, 173, 174, 175, 176, 177] 173 177 checked
end AK3.FactorBridge
