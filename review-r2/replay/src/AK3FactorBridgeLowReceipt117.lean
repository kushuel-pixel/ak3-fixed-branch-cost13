import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1930, 1931, 1932, 1933, 1930, 1931, 2269, 1932, 1933, 2270, 2271]
private theorem checked : checkLowReceipt 117 receipt 2271 = true := by decide +kernel
theorem lowReceipt117 (rev : ReverseAll) : CheckedLow 117 :=
  checked_low rev 117 receipt 2271 checked
end AK3.FactorBridge
