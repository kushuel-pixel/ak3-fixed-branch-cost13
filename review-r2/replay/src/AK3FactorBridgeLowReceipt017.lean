import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [194, 195, 196, 197, 199, 200, 398, 401, 399, 400, 402, 403, 404, 405]
private theorem checked : checkLowReceipt 17 receipt 405 = true := by decide +kernel
theorem lowReceipt017 (rev : ReverseAll) : CheckedLow 17 :=
  checked_low rev 17 receipt 405 checked
end AK3.FactorBridge
