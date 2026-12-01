import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart14 : lowIdSlice 14 = true := by decide +kernel
#print axioms lowIdsPart14
end AK3.FactorBridge
