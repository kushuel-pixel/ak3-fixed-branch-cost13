import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [192, 193, 2038, 2039, 2040, 2041, 2366, 192, 193, 2038, 2039, 2040, 2041, 2366, 2367, 2368, 2369, 2370, 2371]
private theorem checked : checkLowReceipt 123 receipt 2371 = true := by decide +kernel
theorem lowReceipt123 (rev : ReverseAll) : CheckedLow 123 :=
  checked_low rev 123 receipt 2371 checked
end AK3.FactorBridge
