import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [582, 583, 893, 894, 896, 897, 1211, 610, 611, 1212, 1213, 1214, 1217, 1215, 1216, 1218, 1219, 1220, 1221]
private theorem checked : checkLowReceipt 61 receipt 1221 = true := by decide +kernel
theorem lowReceipt061 (rev : ReverseAll) : CheckedLow 61 :=
  checked_low rev 61 receipt 1221 checked
end AK3.FactorBridge
