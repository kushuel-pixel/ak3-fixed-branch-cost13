import AK3FactorBridgeCycleBase
namespace AK3.FactorBridge
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem cycle5_4 : edgeSlice 5 4 = true := by decide +kernel
#print axioms cycle5_4
end AK3.FactorBridge
