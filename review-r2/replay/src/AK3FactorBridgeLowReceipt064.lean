import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1257, 1258, 1259, 1260, 1261, 1262, 1263, 1257, 1258, 1259, 1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268]
private theorem checked : checkLowReceipt 64 receipt 1268 = true := by decide +kernel
theorem lowReceipt064 (rev : ReverseAll) : CheckedLow 64 :=
  checked_low rev 64 receipt 1268 checked
end AK3.FactorBridge
