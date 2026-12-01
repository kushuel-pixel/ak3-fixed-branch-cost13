import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [786, 787, 857, 858, 859, 860, 861, 862, 863, 864, 865, 866, 869, 867, 868, 870, 871, 872, 873]
private theorem checked : checkLowReceipt 41 receipt 873 = true := by decide +kernel
theorem lowReceipt041 (rev : ReverseAll) : CheckedLow 41 :=
  checked_low rev 41 receipt 873 checked
end AK3.FactorBridge
