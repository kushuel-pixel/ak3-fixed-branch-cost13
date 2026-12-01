import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 26 [506, 523, 524, 525, 264, 265, 526, 527, 528, 314, 315, 332, 333, 529, 530, 531, 532, 533, 534, 535, 536, 537, 546, 547, 548, 549, 192, 193, 387, 388, 550, 553, 551, 552, 554, 555, 556, 557, 558, 559, 560] 556 560 = true := by decide +kernel
theorem cycleReceipt026 (rev : ReverseAll) : CheckedCycle 26 :=
  checked_cycle rev 26 [506, 523, 524, 525, 264, 265, 526, 527, 528, 314, 315, 332, 333, 529, 530, 531, 532, 533, 534, 535, 536, 537, 546, 547, 548, 549, 192, 193, 387, 388, 550, 553, 551, 552, 554, 555, 556, 557, 558, 559, 560] 556 560 checked
end AK3.FactorBridge
