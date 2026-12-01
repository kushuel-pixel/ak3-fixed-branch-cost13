import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1285, 1286, 1287, 1288, 1289, 1290, 1291, 1292, 1293, 1294, 1295, 1296, 1299, 1297, 1298, 1300, 1301, 1302, 1303]
private theorem checked : checkLowReceipt 65 receipt 1303 = true := by decide +kernel
theorem lowReceipt065 (rev : ReverseAll) : CheckedLow 65 :=
  checked_low rev 65 receipt 1303 checked
end AK3.FactorBridge
