import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 40 [771, 772, 774, 775, 776, 777, 815, 798, 799, 800, 816, 779, 780, 802, 803, 817, 771, 772, 774, 775, 776, 777, 815, 825, 826, 827, 828, 779, 780, 829, 830, 831, 121, 122, 832, 833, 834, 835, 836, 837, 771, 772, 774, 775, 776, 777, 815, 818, 838, 839, 840, 743, 841] 838 841 = true := by decide +kernel
theorem cycleReceipt040 (rev : ReverseAll) : CheckedCycle 40 :=
  checked_cycle rev 40 [771, 772, 774, 775, 776, 777, 815, 798, 799, 800, 816, 779, 780, 802, 803, 817, 771, 772, 774, 775, 776, 777, 815, 825, 826, 827, 828, 779, 780, 829, 830, 831, 121, 122, 832, 833, 834, 835, 836, 837, 771, 772, 774, 775, 776, 777, 815, 818, 838, 839, 840, 743, 841] 838 841 checked
end AK3.FactorBridge
