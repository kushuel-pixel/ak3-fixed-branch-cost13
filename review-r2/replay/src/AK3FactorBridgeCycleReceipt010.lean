import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 10 [210, 211, 212, 213, 192, 193, 214, 215, 216, 194, 195, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 242, 243, 244, 245, 228, 229, 246, 247, 248, 251, 249, 250, 252, 253, 254, 255, 256, 257, 258] 254 258 = true := by decide +kernel
theorem cycleReceipt010 (rev : ReverseAll) : CheckedCycle 10 :=
  checked_cycle rev 10 [210, 211, 212, 213, 192, 193, 214, 215, 216, 194, 195, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 242, 243, 244, 245, 228, 229, 246, 247, 248, 251, 249, 250, 252, 253, 254, 255, 256, 257, 258] 254 258 checked
end AK3.FactorBridge
