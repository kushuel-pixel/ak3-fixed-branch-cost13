import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [786, 787, 582, 583, 893, 894, 895, 786, 787, 896, 897, 898, 899, 900, 901, 610, 611, 902, 903, 904, 905, 906, 907, 908, 909]
private theorem checked : checkLowReceipt 43 receipt 909 = true := by decide +kernel
theorem lowReceipt043 (rev : ReverseAll) : CheckedLow 43 :=
  checked_low rev 43 receipt 909 checked
end AK3.FactorBridge
