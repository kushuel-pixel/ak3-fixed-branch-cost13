import AK3FactorBridgeCycleBase
namespace AK3.FactorBridge
set_option maxRecDepth 35000
set_option maxHeartbeats 0
theorem cycle3_2 : edgeSlice 3 2 = true := by decide +kernel
#print axioms cycle3_2
end AK3.FactorBridge
