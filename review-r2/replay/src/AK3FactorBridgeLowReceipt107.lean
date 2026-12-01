import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [2038, 2039, 2001, 2002, 2066, 2067, 2068, 2038, 2039, 2069, 2070, 2071, 2072, 2073, 2074, 314, 315, 2075, 2076, 2077, 2078, 2079, 2080, 2081, 2082]
private theorem checked : checkLowReceipt 107 receipt 2082 = true := by decide +kernel
theorem lowReceipt107 (rev : ReverseAll) : CheckedLow 107 :=
  checked_low rev 107 receipt 2082 checked
end AK3.FactorBridge
