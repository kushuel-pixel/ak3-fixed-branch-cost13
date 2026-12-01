import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem rootIdsPart0_1 : rootIdSlice 0 1 = true := by decide +kernel
#print axioms rootIdsPart0_1
end AK3.FactorBridge
