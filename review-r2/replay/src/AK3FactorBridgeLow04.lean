import AK3FactorBridgeRouteCheck
namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem low04 : inspectSlice 40 10 = true := by decide +kernel
#print axioms low04
end AK3.FactorBridge
