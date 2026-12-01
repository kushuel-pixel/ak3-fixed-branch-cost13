import AK3FactorBridgeRouteCheck
namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem low17 : inspectSlice 170 2 = true := by decide +kernel
#print axioms low17
end AK3.FactorBridge
