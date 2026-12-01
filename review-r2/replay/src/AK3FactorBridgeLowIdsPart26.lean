import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart26 : lowIdSlice 26 = true := by decide +kernel
#print axioms lowIdsPart26
end AK3.FactorBridge
