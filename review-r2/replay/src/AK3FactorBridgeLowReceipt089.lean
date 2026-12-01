import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1334, 1335, 1403, 1404, 1406, 1407, 1749, 1412, 1413, 1750, 1751, 1752, 1755, 1753, 1754, 1756, 1757, 1758, 1759]
private theorem checked : checkLowReceipt 89 receipt 1759 = true := by decide +kernel
theorem lowReceipt089 (rev : ReverseAll) : CheckedLow 89 :=
  checked_low rev 89 receipt 1759 checked
end AK3.FactorBridge
