import AK3FactorBridgeCycleBase
namespace AK3.FactorBridge
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem cycle5_2 : edgeSlice 5 2 = true := by decide +kernel
#print axioms cycle5_2
end AK3.FactorBridge
