import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 20 [390, 391, 393, 394, 395, 396, 421, 406, 407, 408, 422, 194, 195, 217, 218, 423, 390, 391, 393, 394, 395, 396, 421, 425, 436, 437, 438, 439, 194, 195, 440, 441, 442, 228, 229, 443, 444, 445, 446, 447, 448, 390, 391, 393, 394, 395, 396, 421, 424, 449, 450, 451, 362, 452] 449 452 = true := by decide +kernel
theorem cycleReceipt020 (rev : ReverseAll) : CheckedCycle 20 :=
  checked_cycle rev 20 [390, 391, 393, 394, 395, 396, 421, 406, 407, 408, 422, 194, 195, 217, 218, 423, 390, 391, 393, 394, 395, 396, 421, 425, 436, 437, 438, 439, 194, 195, 440, 441, 442, 228, 229, 443, 444, 445, 446, 447, 448, 390, 391, 393, 394, 395, 396, 421, 424, 449, 450, 451, 362, 452] 449 452 checked
end AK3.FactorBridge
