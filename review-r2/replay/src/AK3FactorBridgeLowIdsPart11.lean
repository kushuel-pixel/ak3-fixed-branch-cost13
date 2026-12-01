import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart11 : lowIdSlice 11 = true := by decide +kernel
#print axioms lowIdsPart11
end AK3.FactorBridge
