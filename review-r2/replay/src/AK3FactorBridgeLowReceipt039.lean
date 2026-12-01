import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [779, 780, 121, 122, 123, 124, 819, 779, 780, 121, 122, 123, 124, 819, 820, 821, 822, 823, 824]
private theorem checked : checkLowReceipt 39 receipt 824 = true := by decide +kernel
theorem lowReceipt039 (rev : ReverseAll) : CheckedLow 39 :=
  checked_low rev 39 receipt 824 checked
end AK3.FactorBridge
