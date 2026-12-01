import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart27 : lowIdSlice 27 = true := by decide +kernel
#print axioms lowIdsPart27
end AK3.FactorBridge
