import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [698, 699, 659, 660, 728, 729, 730, 698, 699, 731, 732, 733, 734, 735, 736, 65, 66, 737, 738, 739, 740, 741, 742, 743, 744]
private theorem checked : checkLowReceipt 35 receipt 744 = true := by decide +kernel
theorem lowReceipt035 (rev : ReverseAll) : CheckedLow 35 :=
  checked_low rev 35 receipt 744 checked
end AK3.FactorBridge
