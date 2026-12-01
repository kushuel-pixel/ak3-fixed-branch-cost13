import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [582, 583, 698, 699, 3216, 3217, 3218, 582, 583, 3219, 3220, 3221, 3222, 3223, 3224, 2863, 2864, 3225, 3226, 3227, 3228, 3229, 3230, 3231, 3232]
private theorem checked : checkLowReceipt 167 receipt 3232 = true := by decide +kernel
theorem lowReceipt167 (rev : ReverseAll) : CheckedLow 167 :=
  checked_low rev 167 receipt 3232 checked
end AK3.FactorBridge
