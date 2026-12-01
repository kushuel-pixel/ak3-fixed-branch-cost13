import AK3FactorBridgeInputCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem split_part07 : splitChunk 7 = true := by decide +kernel
end AK3.FactorBridge
