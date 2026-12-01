import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 34 [669, 686, 687, 688, 610, 611, 689, 690, 691, 648, 649, 692, 693, 694, 695, 696, 697, 707, 708, 709, 710, 698, 699, 711, 712, 713, 716, 714, 715, 717, 718, 719, 720, 721, 722, 723] 719 723 = true := by decide +kernel
theorem cycleReceipt034 (rev : ReverseAll) : CheckedCycle 34 :=
  checked_cycle rev 34 [669, 686, 687, 688, 610, 611, 689, 690, 691, 648, 649, 692, 693, 694, 695, 696, 697, 707, 708, 709, 710, 698, 699, 711, 712, 713, 716, 714, 715, 717, 718, 719, 720, 721, 722, 723] 719 723 checked
end AK3.FactorBridge
