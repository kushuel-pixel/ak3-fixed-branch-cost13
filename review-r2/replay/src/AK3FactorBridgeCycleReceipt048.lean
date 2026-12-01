import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 48 [936, 937, 944, 945, 946, 959, 584, 585, 600, 601, 960, 936, 937, 962, 976, 977, 978, 979, 584, 585, 980, 981, 982, 610, 611, 983, 984, 985, 986, 987, 988, 936, 937, 961, 989, 990, 991, 908, 992] 989 992 = true := by decide +kernel
theorem cycleReceipt048 (rev : ReverseAll) : CheckedCycle 48 :=
  checked_cycle rev 48 [936, 937, 944, 945, 946, 959, 584, 585, 600, 601, 960, 936, 937, 962, 976, 977, 978, 979, 584, 585, 980, 981, 982, 610, 611, 983, 984, 985, 986, 987, 988, 936, 937, 961, 989, 990, 991, 908, 992] 989 992 checked
end AK3.FactorBridge
