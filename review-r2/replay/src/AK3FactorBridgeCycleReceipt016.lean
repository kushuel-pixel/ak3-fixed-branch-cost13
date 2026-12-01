import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 16 [306, 307, 309, 310, 311, 312, 345, 328, 329, 330, 346, 314, 315, 332, 333, 347, 306, 307, 309, 310, 311, 312, 345, 349, 364, 365, 366, 367, 314, 315, 368, 369, 370, 192, 193, 371, 372, 373, 374, 375, 376, 306, 307, 309, 310, 311, 312, 345, 348, 377, 378, 379, 278, 380] 377 380 = true := by decide +kernel
theorem cycleReceipt016 (rev : ReverseAll) : CheckedCycle 16 :=
  checked_cycle rev 16 [306, 307, 309, 310, 311, 312, 345, 328, 329, 330, 346, 314, 315, 332, 333, 347, 306, 307, 309, 310, 311, 312, 345, 349, 364, 365, 366, 367, 314, 315, 368, 369, 370, 192, 193, 371, 372, 373, 374, 375, 376, 306, 307, 309, 310, 311, 312, 345, 348, 377, 378, 379, 278, 380] 377 380 checked
end AK3.FactorBridge
