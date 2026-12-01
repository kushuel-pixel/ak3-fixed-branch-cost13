import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 32 [603, 604, 605, 606, 607, 608, 609, 629, 630, 631, 632, 610, 611, 633, 634, 635, 603, 604, 605, 606, 607, 608, 609, 647, 669, 670, 671, 672, 610, 611, 673, 674, 675, 648, 649, 676, 677, 678, 679, 680, 681, 603, 604, 605, 606, 607, 608, 609, 646, 682, 683, 684, 592, 685] 682 685 = true := by decide +kernel
theorem cycleReceipt032 (rev : ReverseAll) : CheckedCycle 32 :=
  checked_cycle rev 32 [603, 604, 605, 606, 607, 608, 609, 629, 630, 631, 632, 610, 611, 633, 634, 635, 603, 604, 605, 606, 607, 608, 609, 647, 669, 670, 671, 672, 610, 611, 673, 674, 675, 648, 649, 676, 677, 678, 679, 680, 681, 603, 604, 605, 606, 607, 608, 609, 646, 682, 683, 684, 592, 685] 682 685 checked
end AK3.FactorBridge
