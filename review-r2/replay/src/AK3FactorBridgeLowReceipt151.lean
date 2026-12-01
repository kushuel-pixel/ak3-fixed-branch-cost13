import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [88, 89, 2891, 2892, 2893, 2894, 2895, 2896, 2897, 1456, 1457, 2898, 2899, 2900, 2901, 2902, 2903, 2904, 2905]
private theorem checked : checkLowReceipt 151 receipt 2905 = true := by decide +kernel
theorem lowReceipt151 (rev : ReverseAll) : CheckedLow 151 :=
  checked_low rev 151 receipt 2905 checked
end AK3.FactorBridge
