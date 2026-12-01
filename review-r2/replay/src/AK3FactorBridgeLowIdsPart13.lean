import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart13 : lowIdSlice 13 = true := by decide +kernel
#print axioms lowIdsPart13
end AK3.FactorBridge
