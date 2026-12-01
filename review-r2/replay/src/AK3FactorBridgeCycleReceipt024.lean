import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 24 [460, 461, 463, 464, 465, 466, 491, 476, 477, 478, 492, 264, 265, 303, 304, 493, 460, 461, 463, 464, 465, 466, 491, 495, 506, 507, 508, 509, 264, 265, 510, 511, 512, 314, 315, 513, 514, 515, 516, 517, 518, 460, 461, 463, 464, 465, 466, 491, 494, 519, 520, 521, 434, 522] 519 522 = true := by decide +kernel
theorem cycleReceipt024 (rev : ReverseAll) : CheckedCycle 24 :=
  checked_cycle rev 24 [460, 461, 463, 464, 465, 466, 491, 476, 477, 478, 492, 264, 265, 303, 304, 493, 460, 461, 463, 464, 465, 466, 491, 495, 506, 507, 508, 509, 264, 265, 510, 511, 512, 314, 315, 513, 514, 515, 516, 517, 518, 460, 461, 463, 464, 465, 466, 491, 494, 519, 520, 521, 434, 522] 519 522 checked
end AK3.FactorBridge
