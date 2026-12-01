import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [617, 618, 779, 780, 2971, 2972, 2973, 617, 618, 2974, 2975, 2976, 2977, 2978, 2979, 65, 66, 2980, 2981, 2982, 2983, 2984, 2985, 2986, 2987]
private theorem checked : checkLowReceipt 155 receipt 2987 = true := by decide +kernel
theorem lowReceipt155 (rev : ReverseAll) : CheckedLow 155 :=
  checked_low rev 155 receipt 2987 checked
end AK3.FactorBridge
