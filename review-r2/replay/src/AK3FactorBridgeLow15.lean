import AK3FactorBridgeRouteCheck
namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem low15 : inspectSlice 150 10 = true := by decide +kernel
#print axioms low15
end AK3.FactorBridge
