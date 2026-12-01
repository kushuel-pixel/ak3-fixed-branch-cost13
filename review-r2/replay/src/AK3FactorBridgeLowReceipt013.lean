import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [314, 315, 316, 317, 318, 319, 320, 323, 321, 322, 324, 325, 326, 327]
private theorem checked : checkLowReceipt 13 receipt 327 = true := by decide +kernel
theorem lowReceipt013 (rev : ReverseAll) : CheckedLow 13 :=
  checked_low rev 13 receipt 327 checked
end AK3.FactorBridge
