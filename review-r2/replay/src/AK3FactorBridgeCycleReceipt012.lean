import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 12 [220, 221, 223, 224, 225, 226, 259, 242, 243, 244, 260, 228, 229, 246, 247, 261, 220, 221, 223, 224, 225, 226, 259, 263, 280, 281, 282, 283, 228, 229, 284, 285, 286, 264, 265, 287, 288, 289, 290, 291, 292, 220, 221, 223, 224, 225, 226, 259, 262, 293, 294, 295, 208, 296] 293 296 = true := by decide +kernel
theorem cycleReceipt012 (rev : ReverseAll) : CheckedCycle 12 :=
  checked_cycle rev 12 [220, 221, 223, 224, 225, 226, 259, 242, 243, 244, 260, 228, 229, 246, 247, 261, 220, 221, 223, 224, 225, 226, 259, 263, 280, 281, 282, 283, 228, 229, 284, 285, 286, 264, 265, 287, 288, 289, 290, 291, 292, 220, 221, 223, 224, 225, 226, 259, 262, 293, 294, 295, 208, 296] 293 296 checked
end AK3.FactorBridge
