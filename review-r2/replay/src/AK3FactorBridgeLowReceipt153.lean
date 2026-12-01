import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private def receipt : List Nat := [617, 618, 2934, 2935, 2936, 2937, 2938, 1930, 1931, 2939, 2940, 2941, 2944, 2942, 2943, 2945, 2946, 2947, 2948]
private theorem checked : checkLowReceipt 153 receipt 2948 = true := by decide +kernel
theorem lowReceipt153 (rev : ReverseAll) : CheckedLow 153 :=
  checked_low rev 153 receipt 2948 checked
end AK3.FactorBridge
