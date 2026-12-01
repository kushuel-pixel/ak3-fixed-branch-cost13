import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [610, 611, 659, 660, 3059, 3060, 3061, 610, 611, 3062, 3063, 3064, 3065, 3066, 3067, 3068, 3069, 3070, 3071, 3072]
private theorem checked : checkLowReceipt 159 receipt 3072 = true := by decide +kernel
theorem lowReceipt159 (rev : ReverseAll) : CheckedLow 159 :=
  checked_low rev 159 receipt 3072 checked
end AK3.FactorBridge
