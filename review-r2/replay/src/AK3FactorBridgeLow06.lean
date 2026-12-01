import AK3FactorBridgeRouteCheck
namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem low06 : inspectSlice 60 10 = true := by decide +kernel
#print axioms low06
end AK3.FactorBridge
