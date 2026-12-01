import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 50 [976, 993, 994, 995, 584, 585, 996, 997, 998, 610, 611, 633, 634, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1019, 1020, 1021, 1022, 648, 649, 692, 693, 1023, 1026, 1024, 1025, 1027, 1028, 1029, 1030, 1031, 1032, 1033] 1029 1033 = true := by decide +kernel
theorem cycleReceipt050 (rev : ReverseAll) : CheckedCycle 50 :=
  checked_cycle rev 50 [976, 993, 994, 995, 584, 585, 996, 997, 998, 610, 611, 633, 634, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1019, 1020, 1021, 1022, 648, 649, 692, 693, 1023, 1026, 1024, 1025, 1027, 1028, 1029, 1030, 1031, 1032, 1033] 1029 1033 checked
end AK3.FactorBridge
