import AK3FactorBridgeRouteCheck
namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem low05 : inspectSlice 50 10 = true := by decide +kernel
#print axioms low05
end AK3.FactorBridge
