import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem rootIdsPart1_3 : rootIdSlice 1 3 = true := by decide +kernel
#print axioms rootIdsPart1_3
end AK3.FactorBridge
