import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1259, 1260, 1285, 1286, 1287, 1288, 1640, 1259, 1260, 1289, 1290, 1641, 1642, 1643, 1644, 1292, 1293, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652]
private theorem checked : checkLowReceipt 83 receipt 1652 = true := by decide +kernel
theorem lowReceipt083 (rev : ReverseAll) : CheckedLow 83 :=
  checked_low rev 83 receipt 1652 checked
end AK3.FactorBridge
