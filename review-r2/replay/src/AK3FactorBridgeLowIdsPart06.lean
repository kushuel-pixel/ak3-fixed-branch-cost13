import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart06 : lowIdSlice 6 = true := by decide +kernel
#print axioms lowIdsPart06
end AK3.FactorBridge
