import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [779, 780, 1956, 1957, 1958, 1959, 1960, 1961, 1962, 1963, 1964, 1965, 1968, 1966, 1967, 1969, 1970, 1971, 1972]
private theorem checked : checkLowReceipt 101 receipt 1972 = true := by decide +kernel
theorem lowReceipt101 (rev : ReverseAll) : CheckedLow 101 :=
  checked_low rev 101 receipt 1972 checked
end AK3.FactorBridge
