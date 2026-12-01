import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [192, 193, 194, 195, 196, 197, 198, 192, 193, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209]
private theorem checked : checkLowReceipt 8 receipt 209 = true := by decide +kernel
theorem lowReceipt008 (rev : ReverseAll) : CheckedLow 8 :=
  checked_low rev 8 receipt 209 checked
end AK3.FactorBridge
