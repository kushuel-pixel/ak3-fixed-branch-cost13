import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 36 [695, 696, 707, 708, 709, 724, 698, 699, 711, 712, 725, 695, 696, 727, 745, 746, 747, 748, 698, 699, 749, 750, 751, 659, 660, 752, 753, 754, 755, 756, 757, 695, 696, 726, 758, 759, 760, 667, 761] 758 761 = true := by decide +kernel
theorem cycleReceipt036 (rev : ReverseAll) : CheckedCycle 36 :=
  checked_cycle rev 36 [695, 696, 707, 708, 709, 724, 698, 699, 711, 712, 725, 695, 696, 727, 745, 746, 747, 748, 698, 699, 749, 750, 751, 659, 660, 752, 753, 754, 755, 756, 757, 695, 696, 726, 758, 759, 760, 667, 761] 758 761 checked
end AK3.FactorBridge
