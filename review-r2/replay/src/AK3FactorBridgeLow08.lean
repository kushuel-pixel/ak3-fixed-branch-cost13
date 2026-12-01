import AK3FactorBridgeRouteCheck
namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem low08 : inspectSlice 80 10 = true := by decide +kernel
#print axioms low08
end AK3.FactorBridge
