import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart01 : lowIdSlice 1 = true := by decide +kernel
#print axioms lowIdsPart01
end AK3.FactorBridge
