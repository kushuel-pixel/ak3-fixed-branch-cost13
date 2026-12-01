import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 38 [745, 762, 763, 764, 698, 699, 765, 766, 767, 659, 660, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 798, 799, 800, 801, 779, 780, 802, 803, 804, 807, 805, 806, 808, 809, 810, 811, 812, 813, 814] 810 814 = true := by decide +kernel
theorem cycleReceipt038 (rev : ReverseAll) : CheckedCycle 38 :=
  checked_cycle rev 38 [745, 762, 763, 764, 698, 699, 765, 766, 767, 659, 660, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 798, 799, 800, 801, 779, 780, 802, 803, 804, 807, 805, 806, 808, 809, 810, 811, 812, 813, 814] 810 814 checked
end AK3.FactorBridge
