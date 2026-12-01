import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem rootIdsPart1_1 : rootIdSlice 1 1 = true := by decide +kernel
#print axioms rootIdsPart1_1
end AK3.FactorBridge
