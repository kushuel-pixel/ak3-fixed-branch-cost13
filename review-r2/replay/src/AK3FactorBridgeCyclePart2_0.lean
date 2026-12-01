import AK3FactorBridgeCycleBase
namespace AK3.FactorBridge
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem cycle2_0 : edgeSlice 2 0 = true := by decide +kernel
#print axioms cycle2_0
end AK3.FactorBridge
