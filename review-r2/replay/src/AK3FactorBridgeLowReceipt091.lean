import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1334, 1335, 1456, 1457, 1458, 1459, 1777, 1334, 1335, 1460, 1461, 1778, 1779, 1780, 1781, 1463, 1464, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789]
private theorem checked : checkLowReceipt 91 receipt 1789 = true := by decide +kernel
theorem lowReceipt091 (rev : ReverseAll) : CheckedLow 91 :=
  checked_low rev 91 receipt 1789 checked
end AK3.FactorBridge
