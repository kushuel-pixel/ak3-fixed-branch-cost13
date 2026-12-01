import AK3FactorBridgeRouteCheck
namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem low09 : inspectSlice 90 10 = true := by decide +kernel
#print axioms low09
end AK3.FactorBridge
