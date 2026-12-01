import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [610, 611, 648, 649, 650, 651, 652, 610, 611, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668]
private theorem checked : checkLowReceipt 31 receipt 668 = true := by decide +kernel
theorem lowReceipt031 (rev : ReverseAll) : CheckedLow 31 :=
  checked_low rev 31 receipt 668 checked
end AK3.FactorBridge
