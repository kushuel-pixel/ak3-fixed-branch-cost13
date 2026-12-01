import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 7 [143, 144, 146, 147, 148, 149, 178, 164, 165, 166, 179, 143, 144, 146, 147, 148, 149, 178, 181, 73, 182, 183, 184, 185, 186, 187, 143, 144, 146, 147, 148, 149, 178, 180, 188, 189, 190, 127, 191] 188 191 = true := by decide +kernel
theorem cycleReceipt007 (rev : ReverseAll) : CheckedCycle 7 :=
  checked_cycle rev 7 [143, 144, 146, 147, 148, 149, 178, 164, 165, 166, 179, 143, 144, 146, 147, 148, 149, 178, 181, 73, 182, 183, 184, 185, 186, 187, 143, 144, 146, 147, 148, 149, 178, 180, 188, 189, 190, 127, 191] 188 191 checked
end AK3.FactorBridge
