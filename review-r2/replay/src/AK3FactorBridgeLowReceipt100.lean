import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [1928, 1929, 1930, 1931, 1932, 1933, 1934, 1928, 1929, 1930, 1931, 1932, 1933, 1934, 1935, 1936, 1937, 1938, 1939]
private theorem checked : checkLowReceipt 100 receipt 1939 = true := by decide +kernel
theorem lowReceipt100 (rev : ReverseAll) : CheckedLow 100 :=
  checked_low rev 100 receipt 1939 checked
end AK3.FactorBridge
