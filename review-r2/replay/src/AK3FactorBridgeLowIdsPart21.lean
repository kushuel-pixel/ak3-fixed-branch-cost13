import AK3FactorBridgeIdCert
namespace AK3.FactorBridge
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lowIdsPart21 : lowIdSlice 21 = true := by decide +kernel
#print axioms lowIdsPart21
end AK3.FactorBridge
