import AK3FactorBridgeCycleBase
namespace AK3.FactorBridge
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem cycle3_3 : edgeSlice 3 3 = true := by decide +kernel
#print axioms cycle3_3
end AK3.FactorBridge
