import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart10 : lowIdSlice 10 = true := by decide +kernel
#print axioms lowIdsPart10
end AK3.FactorBridge
