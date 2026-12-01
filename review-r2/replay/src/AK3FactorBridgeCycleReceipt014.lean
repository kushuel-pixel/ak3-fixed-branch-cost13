import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 14 [280, 297, 298, 299, 228, 229, 300, 301, 302, 264, 265, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 328, 329, 330, 331, 314, 315, 332, 333, 334, 337, 335, 336, 338, 339, 340, 341, 342, 343, 344] 340 344 = true := by decide +kernel
theorem cycleReceipt014 (rev : ReverseAll) : CheckedCycle 14 :=
  checked_cycle rev 14 [280, 297, 298, 299, 228, 229, 300, 301, 302, 264, 265, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 328, 329, 330, 331, 314, 315, 332, 333, 334, 337, 335, 336, 338, 339, 340, 341, 342, 343, 344] 340 344 checked
end AK3.FactorBridge
