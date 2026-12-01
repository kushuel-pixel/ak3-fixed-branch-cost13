import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart20 : lowIdSlice 20 = true := by decide +kernel
#print axioms lowIdsPart20
end AK3.FactorBridge
