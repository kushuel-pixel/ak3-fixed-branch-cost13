import AK3FactorBridgeRouteCheck
namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem low12 : inspectSlice 120 10 = true := by decide +kernel
#print axioms low12
end AK3.FactorBridge
