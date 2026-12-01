import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 42 [825, 842, 843, 779, 780, 844, 845, 846, 121, 122, 847, 848, 849, 850, 851, 852, 853, 854, 855, 856, 874, 875, 876, 877, 786, 787, 878, 879, 880, 883, 881, 882, 884, 885, 886, 887, 888, 889, 890] 886 890 = true := by decide +kernel
theorem cycleReceipt042 (rev : ReverseAll) : CheckedCycle 42 :=
  checked_cycle rev 42 [825, 842, 843, 779, 780, 844, 845, 846, 121, 122, 847, 848, 849, 850, 851, 852, 853, 854, 855, 856, 874, 875, 876, 877, 786, 787, 878, 879, 880, 883, 881, 882, 884, 885, 886, 887, 888, 889, 890] 886 890 checked
end AK3.FactorBridge
