import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [2122, 2123, 2001, 2002, 2722, 2723, 2724, 2122, 2123, 2725, 2726, 2727, 2728, 2729, 2730, 584, 585, 2731, 2732, 2733, 2734, 2735, 2736, 2737, 2738]
private theorem checked : checkLowReceipt 143 receipt 2738 = true := by decide +kernel
theorem lowReceipt143 (rev : ReverseAll) : CheckedLow 143 :=
  checked_low rev 143 receipt 2738 checked
end AK3.FactorBridge
