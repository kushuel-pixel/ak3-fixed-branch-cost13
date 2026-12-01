import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 624, 622, 623, 625, 626, 627, 628]
private theorem checked : checkLowReceipt 29 receipt 628 = true := by decide +kernel
theorem lowReceipt029 (rev : ReverseAll) : CheckedLow 29 :=
  checked_low rev 29 receipt 628 checked
end AK3.FactorBridge
