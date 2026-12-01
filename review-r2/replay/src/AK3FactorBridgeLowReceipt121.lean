import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [192, 193, 1992, 1993, 1995, 1996, 2336, 2001, 2002, 2337, 2338, 2339, 2342, 2340, 2341, 2343, 2344, 2345, 2346]
private theorem checked : checkLowReceipt 121 receipt 2346 = true := by decide +kernel
theorem lowReceipt121 (rev : ReverseAll) : CheckedLow 121 :=
  checked_low rev 121 receipt 2346 checked
end AK3.FactorBridge
