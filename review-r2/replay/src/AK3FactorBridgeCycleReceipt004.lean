import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 4 [77, 78, 80, 81, 82, 83, 112, 98, 99, 100, 113, 77, 78, 80, 81, 82, 83, 112, 115, 129, 130, 131, 132, 133, 134, 135, 77, 78, 80, 81, 82, 83, 112, 114, 136, 137, 138, 71, 139] 136 139 = true := by decide +kernel
theorem cycleReceipt004 (rev : ReverseAll) : CheckedCycle 4 :=
  checked_cycle rev 4 [77, 78, 80, 81, 82, 83, 112, 98, 99, 100, 113, 77, 78, 80, 81, 82, 83, 112, 115, 129, 130, 131, 132, 133, 134, 135, 77, 78, 80, 81, 82, 83, 112, 114, 136, 137, 138, 71, 139] 136 139 checked
end AK3.FactorBridge
