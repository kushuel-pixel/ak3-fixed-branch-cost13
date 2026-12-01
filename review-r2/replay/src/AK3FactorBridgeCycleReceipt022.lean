import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 22 [436, 453, 454, 455, 194, 195, 456, 457, 458, 228, 229, 246, 247, 459, 460, 461, 462, 463, 464, 465, 466, 467, 476, 477, 478, 479, 264, 265, 303, 304, 480, 483, 481, 482, 484, 485, 486, 487, 488, 489, 490] 486 490 = true := by decide +kernel
theorem cycleReceipt022 (rev : ReverseAll) : CheckedCycle 22 :=
  checked_cycle rev 22 [436, 453, 454, 455, 194, 195, 456, 457, 458, 228, 229, 246, 247, 459, 460, 461, 462, 463, 464, 465, 466, 467, 476, 477, 478, 479, 264, 265, 303, 304, 480, 483, 481, 482, 484, 485, 486, 487, 488, 489, 490] 486 490 checked
end AK3.FactorBridge
