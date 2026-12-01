import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1463, 1464, 1536, 1537, 1538, 1539, 1540, 88, 89, 1541, 1542, 1543, 1546, 1544, 1545, 1547, 1548, 1549, 1550]
private theorem checked : checkLowReceipt 77 receipt 1550 = true := by decide +kernel
theorem lowReceipt077 (rev : ReverseAll) : CheckedLow 77 :=
  checked_low rev 77 receipt 1550 checked
end AK3.FactorBridge
