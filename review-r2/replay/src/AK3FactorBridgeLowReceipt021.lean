import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [264, 265, 266, 267, 269, 270, 468, 471, 469, 470, 472, 473, 474, 475]
private theorem checked : checkLowReceipt 21 receipt 475 = true := by decide +kernel
theorem lowReceipt021 (rev : ReverseAll) : CheckedLow 21 :=
  checked_low rev 21 receipt 475 checked
end AK3.FactorBridge
