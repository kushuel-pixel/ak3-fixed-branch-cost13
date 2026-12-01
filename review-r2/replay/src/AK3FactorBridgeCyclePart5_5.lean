import AK3FactorBridgeCycleBase
namespace AK3.FactorBridge
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem cycle5_5 : edgeSlice 5 5 = true := by decide +kernel
#print axioms cycle5_5
end AK3.FactorBridge
