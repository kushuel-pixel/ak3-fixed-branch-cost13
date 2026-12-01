import AK3FactorBridgeRouteCheck
namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem cycle1 : inspectCycle 1 = true := by decide +kernel
#print axioms cycle1
end AK3.FactorBridge
