import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 30 [594, 595, 596, 582, 583, 597, 598, 599, 584, 585, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 629, 630, 631, 632, 610, 611, 633, 634, 635, 638, 636, 637, 639, 640, 641, 642, 643, 644, 645] 641 645 = true := by decide +kernel
theorem cycleReceipt030 (rev : ReverseAll) : CheckedCycle 30 :=
  checked_cycle rev 30 [594, 595, 596, 582, 583, 597, 598, 599, 584, 585, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 629, 630, 631, 632, 610, 611, 633, 634, 635, 638, 636, 637, 639, 640, 641, 642, 643, 644, 645] 641 645 checked
end AK3.FactorBridge
