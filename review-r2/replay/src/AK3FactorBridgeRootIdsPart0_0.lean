import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem rootIdsPart0_0 : rootIdSlice 0 0 = true := by decide +kernel
#print axioms rootIdsPart0_0
end AK3.FactorBridge
