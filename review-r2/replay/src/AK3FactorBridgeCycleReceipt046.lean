import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 46 [910, 927, 928, 929, 786, 787, 930, 931, 932, 582, 583, 933, 934, 935, 936, 937, 938, 944, 945, 946, 947, 584, 585, 600, 601, 948, 951, 949, 950, 952, 953, 954, 955, 956, 957, 958] 954 958 = true := by decide +kernel
theorem cycleReceipt046 (rev : ReverseAll) : CheckedCycle 46 :=
  checked_cycle rev 46 [910, 927, 928, 929, 786, 787, 930, 931, 932, 582, 583, 933, 934, 935, 936, 937, 938, 944, 945, 946, 947, 584, 585, 600, 601, 948, 951, 949, 950, 952, 953, 954, 955, 956, 957, 958] 954 958 checked
end AK3.FactorBridge
