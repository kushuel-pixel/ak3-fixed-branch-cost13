import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [648, 649, 650, 651, 653, 654, 1008, 659, 660, 1009, 1010, 1011, 1014, 1012, 1013, 1015, 1016, 1017, 1018]
private theorem checked : checkLowReceipt 49 receipt 1018 = true := by decide +kernel
theorem lowReceipt049 (rev : ReverseAll) : CheckedLow 49 :=
  checked_low rev 49 receipt 1018 checked
end AK3.FactorBridge
