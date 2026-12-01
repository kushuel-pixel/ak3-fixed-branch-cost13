import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1259, 1260, 3136, 3137, 3138, 3139, 3140, 3141, 3142, 1373, 1374, 3143, 3144, 3145, 3146, 3147, 3148, 3149, 3150]
private theorem checked : checkLowReceipt 163 receipt 3150 = true := by decide +kernel
theorem lowReceipt163 (rev : ReverseAll) : CheckedLow 163 :=
  checked_low rev 163 receipt 3150 checked
end AK3.FactorBridge
