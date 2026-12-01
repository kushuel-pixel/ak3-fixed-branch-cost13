import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 44 [850, 851, 852, 853, 854, 855, 856, 874, 875, 876, 877, 786, 787, 878, 879, 880, 850, 851, 852, 853, 854, 855, 856, 892, 910, 911, 912, 913, 786, 787, 914, 915, 916, 582, 583, 917, 918, 919, 920, 921, 922, 850, 851, 852, 853, 854, 855, 856, 891, 923, 924, 925, 823, 926] 923 926 = true := by decide +kernel
theorem cycleReceipt044 (rev : ReverseAll) : CheckedCycle 44 :=
  checked_cycle rev 44 [850, 851, 852, 853, 854, 855, 856, 874, 875, 876, 877, 786, 787, 878, 879, 880, 850, 851, 852, 853, 854, 855, 856, 892, 910, 911, 912, 913, 786, 787, 914, 915, 916, 582, 583, 917, 918, 919, 920, 921, 922, 850, 851, 852, 853, 854, 855, 856, 891, 923, 924, 925, 823, 926] 923 926 checked
end AK3.FactorBridge
