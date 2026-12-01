import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [2038, 2039, 2040, 2041, 2038, 2039, 2042, 2040, 2041, 2043, 2044]
private theorem checked : checkLowReceipt 105 receipt 2044 = true := by decide +kernel
theorem lowReceipt105 (rev : ReverseAll) : CheckedLow 105 :=
  checked_low rev 105 receipt 2044 checked
end AK3.FactorBridge
