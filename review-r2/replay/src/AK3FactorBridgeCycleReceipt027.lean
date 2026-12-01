import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 27 [530, 531, 533, 534, 535, 536, 561, 546, 547, 548, 562, 192, 193, 387, 388, 563, 530, 531, 533, 534, 535, 536, 561, 565, 210, 566, 567, 568, 192, 193, 569, 570, 571, 194, 195, 572, 573, 574, 575, 576, 577, 530, 531, 533, 534, 535, 536, 561, 564, 578, 579, 580, 504, 581] 578 581 = true := by decide +kernel
theorem cycleReceipt027 (rev : ReverseAll) : CheckedCycle 27 :=
  checked_cycle rev 27 [530, 531, 533, 534, 535, 536, 561, 546, 547, 548, 562, 192, 193, 387, 388, 563, 530, 531, 533, 534, 535, 536, 561, 565, 210, 566, 567, 568, 192, 193, 569, 570, 571, 194, 195, 572, 573, 574, 575, 576, 577, 530, 531, 533, 534, 535, 536, 561, 564, 578, 579, 580, 504, 581] 578 581 checked
end AK3.FactorBridge
