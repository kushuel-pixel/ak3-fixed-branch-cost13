import AK3FactorBridgeCycleBase
namespace AK3.FactorBridge
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem cycle4_1 : edgeSlice 4 1 = true := by decide +kernel
#print axioms cycle4_1
end AK3.FactorBridge
