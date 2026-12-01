import AK3FactorBridgeRouteCheck
namespace AK3.FactorBridge
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem cycle0 : inspectCycle 0 = true := by decide +kernel
#print axioms cycle0
end AK3.FactorBridge
