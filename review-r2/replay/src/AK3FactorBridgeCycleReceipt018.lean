import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 18 [364, 381, 382, 383, 314, 315, 384, 385, 386, 192, 193, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 406, 407, 408, 409, 194, 195, 217, 218, 410, 413, 411, 412, 414, 415, 416, 417, 418, 419, 420] 416 420 = true := by decide +kernel
theorem cycleReceipt018 (rev : ReverseAll) : CheckedCycle 18 :=
  checked_cycle rev 18 [364, 381, 382, 383, 314, 315, 384, 385, 386, 192, 193, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 406, 407, 408, 409, 194, 195, 217, 218, 410, 413, 411, 412, 414, 415, 416, 417, 418, 419, 420] 416 420 checked
end AK3.FactorBridge
