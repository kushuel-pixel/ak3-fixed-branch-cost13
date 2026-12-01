import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1323, 1324, 1325, 1326, 1328, 1329, 1685, 1334, 1335, 1686, 1687, 1688, 1691, 1689, 1690, 1692, 1693, 1694, 1695]
private theorem checked : checkLowReceipt 85 receipt 1695 = true := by decide +kernel
theorem lowReceipt085 (rev : ReverseAll) : CheckedLow 85 :=
  checked_low rev 85 receipt 1695 checked
end AK3.FactorBridge
