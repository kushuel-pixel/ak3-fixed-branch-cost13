import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 2 [73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 98, 99, 100, 101, 104, 102, 103, 105, 106, 107, 108, 109, 110, 111] 107 111 = true := by decide +kernel
theorem cycleReceipt002 (rev : ReverseAll) : CheckedCycle 2 :=
  checked_cycle rev 2 [73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 98, 99, 100, 101, 104, 102, 103, 105, 106, 107, 108, 109, 110, 111] 107 111 checked
end AK3.FactorBridge
