import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [584, 585, 610, 611, 612, 613, 963, 584, 585, 614, 615, 964, 965, 966, 967, 617, 618, 968, 969, 970, 971, 972, 973, 974, 975]
private theorem checked : checkLowReceipt 47 receipt 975 = true := by decide +kernel
theorem lowReceipt047 (rev : ReverseAll) : CheckedLow 47 :=
  checked_low rev 47 receipt 975 checked
end AK3.FactorBridge
