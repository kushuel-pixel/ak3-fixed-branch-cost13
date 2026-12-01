import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [610, 611, 3022, 3023, 3024, 3025, 3026, 2810, 2811, 3027, 3028, 3029, 3032, 3030, 3031, 3033, 3034, 3035, 3036]
private theorem checked : checkLowReceipt 157 receipt 3036 = true := by decide +kernel
theorem lowReceipt157 (rev : ReverseAll) : CheckedLow 157 :=
  checked_low rev 157 receipt 3036 checked
end AK3.FactorBridge
